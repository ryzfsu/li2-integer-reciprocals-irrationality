/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082P02U : Rat := ((9451093002979059873461 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082P02LogArgument : Rat := ((92585881060137782273293583475665469332118521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082P02AtanArgument : Rat := ((9451093002979059873461 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082P02U_exact : q11EdgeS003G025082X - pinnedEdge 2 = q11EdgeS003G025082P02U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (16 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (9451093002979059873461 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 2) = N3.frac (9451093002979059873461) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P02U = N3.frac (9451093002979059873461) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9451093002979059873461 : Int) * 5124434015719686445000 = (9451093002979059873461 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 2) = q11EdgeS003G025082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P02LogArgument_exact : q11EdgeS003G025082P02U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P02LogArgument := by
  have hBridge1 : q11EdgeS003G025082P02U = N3.frac (9451093002979059873461) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9451093002979059873461 : Int) * (9451093002979059873461 : Int) * (26259823981464991623302801929116738025000000 : Int) = (89323158950959743842171083475665469332118521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082P02U * q11EdgeS003G025082P02U) = N3.frac (89323158950959743842171083475665469332118521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02U ^ 2) = (q11EdgeS003G025082P02U * q11EdgeS003G025082P02U) := pow_two q11EdgeS003G025082P02U
  have hBridge8 : (q11EdgeS003G025082P02U ^ 2) = N3.frac (89323158950959743842171083475665469332118521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((89323158950959743842171083475665469332118521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (92585881060137782273293583475665469332118521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P02U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (92585881060137782273293583475665469332118521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P02LogArgument = N3.frac (92585881060137782273293583475665469332118521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92585881060137782273293583475665469332118521 : Int) * 26259823981464991623302801929116738025000000 = (92585881060137782273293583475665469332118521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082P02U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P02AtanArgument_exact : q11EdgeS003G025082P02U / q11EdgeS003G025082Y = q11EdgeS003G025082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P02U = N3.frac (9451093002979059873461) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9451093002979059873461 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (9451093002979059873461 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P02U / q11EdgeS003G025082Y) = N3.frac (9451093002979059873461) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P02AtanArgument = N3.frac (9451093002979059873461) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9451093002979059873461 : Int) * 1806300669650000000000 = (9451093002979059873461 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P02U / q11EdgeS003G025082Y) = q11EdgeS003G025082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P02LogK : Int := 2
def q11EdgeS003G025082P02LogDown : Rat := ((484576995191 : Rat) / 549755813888)
def q11EdgeS003G025082P02LogUp : Rat := ((969153990383 : Rat) / 1099511627776)
def q11EdgeS003G025082P02LogY : Rat := ((-65178818697 : Rat) / 1034332809079)
theorem q11EdgeS003G025082P02LogK_exact : logRed q11EdgeS003G025082P02LogArgument = q11EdgeS003G025082P02LogK := by
  have hBridge1 : q11EdgeS003G025082P02LogArgument = N3.frac (92585881060137782273293583475665469332118521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11075870266340781654615324509291083365623881 : Int) * 92585881060137782273293583475665469332118521 + (-39050878933566064968168896906599892545853704 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P02LogArgument.num = (92585881060137782273293583475665469332118521 : Int) ∧ q11EdgeS003G025082P02LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (11075870266340781654615324509291083365623881) (-39050878933566064968168896906599892545853704) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 92585881060137782273293583475665469332118521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (92585881060137782273293583475665469332118521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 92585881060137782273293583475665469332118521 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26259823981464991623302801929116738025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26259823981464991623302801929116738025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26259823981464991623302801929116738025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (105039295925859966493211207716466952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92585881060137782273293583475665469332118521 : Int) * 1 * (105039295925859966493211207716466952100000000 : Int) = (92585881060137782273293583475665469332118521 : Int) * 26259823981464991623302801929116738025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P02LogArgument / pow2z (2 : Int)) = N3.frac (92585881060137782273293583475665469332118521) (105039295925859966493211207716466952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (105039295925859966493211207716466952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105039295925859966493211207716466952099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (92585881060137782273293583475665469332118521 : Int) * 3 ≤ (4 : Int) * 105039295925859966493211207716466952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 142399540523026519152964080438871400403644437 rfl
  have hBridge42 : (q11EdgeS003G025082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (105039295925859966493211207716466952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105039295925859966493211207716466952099999999 rfl
  have hInt45 : (2 : Int) * 105039295925859966493211207716466952100000000 ≤ (92585881060137782273293583475665469332118521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67679051328693413833458334994062503796355563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 92585881060137782273293583475665469332118521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G025082P02LogDown_exact : rdn (q11EdgeS003G025082P02LogArgument / pow2z q11EdgeS003G025082P02LogK) = q11EdgeS003G025082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogArgument = N3.frac (92585881060137782273293583475665469332118521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105039295925859966493211207716466952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92585881060137782273293583475665469332118521 : Int) * 1 * (105039295925859966493211207716466952100000000 : Int) = (92585881060137782273293583475665469332118521 : Int) * 26259823981464991623302801929116738025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P02LogArgument / pow2z q11EdgeS003G025082P02LogK) = N3.frac (92585881060137782273293583475665469332118521) (105039295925859966493211207716466952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105039295925859966493211207716466952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (969153990382 : Int) * 105039295925859966493211207716466952100000000 ≤ (92585881060137782273293583475665469332118521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44279782307248588525659191648387881067639296 rfl
  have hInt18 : (92585881060137782273293583475665469332118521 : Int) * 1099511627776 < ((969153990382 : Int)+1) * 105039295925859966493211207716466952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60759513618611377967552016068079071032360703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P02LogArgument / pow2z q11EdgeS003G025082P02LogK)) = N3.frac (969153990382) 1099511627776 := root129_rdn_cert (969153990382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P02LogDown = N3.frac (484576995191) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (969153990382 : Int) * 549755813888 = (484576995191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P02LogArgument / pow2z q11EdgeS003G025082P02LogK)) = q11EdgeS003G025082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P02LogUp_exact : rup (q11EdgeS003G025082P02LogArgument / pow2z q11EdgeS003G025082P02LogK) = q11EdgeS003G025082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G025082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogArgument = N3.frac (92585881060137782273293583475665469332118521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105039295925859966493211207716466952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92585881060137782273293583475665469332118521 : Int) * 1 * (105039295925859966493211207716466952100000000 : Int) = (92585881060137782273293583475665469332118521 : Int) * 26259823981464991623302801929116738025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P02LogArgument / pow2z q11EdgeS003G025082P02LogK) = N3.frac (92585881060137782273293583475665469332118521) (105039295925859966493211207716466952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105039295925859966493211207716466952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((969153990383 : Int)-1) * 105039295925859966493211207716466952100000000 < (92585881060137782273293583475665469332118521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44279782307248588525659191648387881067639295 rfl
  have hInt18 : (92585881060137782273293583475665469332118521 : Int) * 1099511627776 ≤ (969153990383 : Int) * 105039295925859966493211207716466952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60759513618611377967552016068079071032360704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P02LogArgument / pow2z q11EdgeS003G025082P02LogK)) = N3.frac (969153990383) 1099511627776 := root129_rup_cert (969153990383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P02LogUp = N3.frac (969153990383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (969153990383 : Int) * 1099511627776 = (969153990383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P02LogArgument / pow2z q11EdgeS003G025082P02LogK)) = q11EdgeS003G025082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P02LogY_exact : logCoordinate q11EdgeS003G025082P02LogDown = q11EdgeS003G025082P02LogY := by
  have hBridge1 : q11EdgeS003G025082P02LogDown = N3.frac (484576995191) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((484576995191 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-65178818697 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P02LogDown - (1 : Rat)) = N3.frac (-65178818697) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((484576995191 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1034332809079 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P02LogDown + (1 : Rat)) = N3.frac (1034332809079) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-65178818697 : Int) * 549755813888 * (1034332809079 : Int) = (-65178818697 : Int) * 549755813888 * (1034332809079 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P02LogDown - (1 : Rat)) / (q11EdgeS003G025082P02LogDown + (1 : Rat))) = N3.frac (-65178818697) (1034332809079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P02LogDown = ((q11EdgeS003G025082P02LogDown - (1 : Rat)) / (q11EdgeS003G025082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P02LogDown = N3.frac (-65178818697) (1034332809079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt23 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-65178818697 : Int) * 1034332809079 = (-65178818697 : Int) * 1034332809079 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P02LogDown = q11EdgeS003G025082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P02LogH0 : Rat := ((540305737933987235231534712884549113577315652589983604652881183099942554470570215070192902636807444904705086476103393593292 : Rat) / 539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385)
def q11EdgeS003G025082P02LogH1 : Rat := ((505567995837685587747821178545220166387069919156768748157996528440342565269614875825780612961907169 : Rat) / 1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955)
def q11EdgeS003G025082P02LogH2 : Rat := ((94555417367744790360466140492303751106670460541610700194660830635524701792 : Rat) / 471435772820016344410711418468072052862675413555992164219149929997412585585)
def q11EdgeS003G025082P02LogH3 : Rat := ((12629247806176890722860811312486072637623007512215 : Rat) / 88131655495695732688444055766404574450033998864237)
def q11EdgeS003G025082P02LogH4 : Rat := ((11806522464970433284110932 : Rat) / 105914591633788251417995859)
def q11EdgeS003G025082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P02LogP1 : Rat := ((4248278406736396777809 : Rat) / 1069844359937255064828241)
def q11EdgeS003G025082P02LogP2 : Rat := ((18047869421142737895370189599275477714840481 : Rat) / 1144566954489554969979792932031228239610831154081)
def q11EdgeS003G025082P02LogP3 : Rat := ((76672373949438806132666158055538651021430907877111002748835686129 : Rat) / 1224508500831211284183666021994992345097858217028551075893895922071201521)
def q11EdgeS003G025082P02LogP4 : Rat := ((325725590642619105035159458794246987203112940633346221808111345992087971365787276311361 : Rat) / 1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561)
def q11EdgeS003G025082P02LogP5 : Rat := ((1383772993248497682603071870178641025876134831354683144125792572258779376694087941664943475948782595419388049 : Rat) / 1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201)
def q11EdgeS003G025082P02LogP6 : Rat := ((5878652927042582470390980900444861753380069643458232009122610622118565866307304404349114847025938996491620554684267336290203004641 : Rat) / 1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441)
theorem q11EdgeS003G025082P02LogH6_exact : hsum (q11EdgeS003G025082P02LogY ^ 2) 6 0 = q11EdgeS003G025082P02LogH6 := by
  have hBridge1 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt2 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge6 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge8 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P02LogH5_exact : hsum (q11EdgeS003G025082P02LogY ^ 2) 5 1 = q11EdgeS003G025082P02LogH5 := by
  have hBridge1 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt2 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge6 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge8 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4248278406736396777809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1069844359937255064828241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH6)) = q11EdgeS003G025082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 5 0 q11EdgeS003G025082P02LogH6 q11EdgeS003G025082P02LogH5 q11EdgeS003G025082P02LogH6_exact hBridge32
theorem q11EdgeS003G025082P02LogH4_exact : hsum (q11EdgeS003G025082P02LogY ^ 2) 4 2 = q11EdgeS003G025082P02LogH4 := by
  have hBridge1 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt2 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge6 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge8 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogH4 = N3.frac (11806522464970433284110932) (105914591633788251417995859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11768287959309805713110651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4248278406736396777809 : Int) * (1 : Int) * (11768287959309805713110651 : Int) = (4248278406736396777809 : Int) * 1069844359937255064828241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH5) = N3.frac (4248278406736396777809) (11768287959309805713110651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11768287959309805713110651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105914591633788251417995859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11768287959309805713110651 + (4248278406736396777809 : Int) * 9) * (105914591633788251417995859 : Int) = (11806522464970433284110932 : Int) * 9 * 11768287959309805713110651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH5)) = N3.frac (11806522464970433284110932) (105914591633788251417995859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105914591633788251417995859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105914591633788251417995859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11806522464970433284110932 : Int) * 105914591633788251417995859 = (11806522464970433284110932 : Int) * 105914591633788251417995859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH5)) = q11EdgeS003G025082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 4 1 q11EdgeS003G025082P02LogH5 q11EdgeS003G025082P02LogH4 q11EdgeS003G025082P02LogH5_exact hBridge32
theorem q11EdgeS003G025082P02LogH3_exact : hsum (q11EdgeS003G025082P02LogY ^ 2) 3 3 = q11EdgeS003G025082P02LogH3 := by
  have hBridge1 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt2 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge6 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge8 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogH3 = N3.frac (12629247806176890722860811312486072637623007512215) (88131655495695732688444055766404574450033998864237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P02LogH4 = N3.frac (11806522464970433284110932) (105914591633788251417995859) := rfl
  have hInt19 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105914591633788251417995859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12590236499385104669777722252343510635719142694891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4248278406736396777809 : Int) * (11806522464970433284110932 : Int) * (12590236499385104669777722252343510635719142694891 : Int) = (5573043827398007583298437163223143129123545332 : Int) * 1069844359937255064828241 * 105914591633788251417995859 := rfl
  have hBridge23 : ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH4) = N3.frac (5573043827398007583298437163223143129123545332) (12590236499385104669777722252343510635719142694891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12590236499385104669777722252343510635719142694891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88131655495695732688444055766404574450033998864237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12590236499385104669777722252343510635719142694891 + (5573043827398007583298437163223143129123545332 : Int) * 7) * (88131655495695732688444055766404574450033998864237 : Int) = (12629247806176890722860811312486072637623007512215 : Int) * 7 * 12590236499385104669777722252343510635719142694891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH4)) = N3.frac (12629247806176890722860811312486072637623007512215) (88131655495695732688444055766404574450033998864237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88131655495695732688444055766404574450033998864237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88131655495695732688444055766404574450033998864237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12629247806176890722860811312486072637623007512215 : Int) * 88131655495695732688444055766404574450033998864237 = (12629247806176890722860811312486072637623007512215 : Int) * 88131655495695732688444055766404574450033998864237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH4)) = q11EdgeS003G025082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 3 2 q11EdgeS003G025082P02LogH4 q11EdgeS003G025082P02LogH3 q11EdgeS003G025082P02LogH4_exact hBridge32
theorem q11EdgeS003G025082P02LogH2_exact : hsum (q11EdgeS003G025082P02LogY ^ 2) 2 4 = q11EdgeS003G025082P02LogH2 := by
  have hBridge1 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt2 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge6 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge8 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogH2 = N3.frac (94555417367744790360466140492303751106670460541610700194660830635524701792) (471435772820016344410711418468072052862675413555992164219149929997412585585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P02LogH3 = N3.frac (12629247806176890722860811312486072637623007512215) (88131655495695732688444055766404574450033998864237) := rfl
  have hInt19 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88131655495695732688444055766404574450033998864237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (94287154564003268882142283693614410572535082711198432843829985999482517117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4248278406736396777809 : Int) * (12629247806176890722860811312486072637623007512215 : Int) * (94287154564003268882142283693614410572535082711198432843829985999482517117 : Int) = (53652560748304295664771359737868106827075566082453470166168927208436935 : Int) * 1069844359937255064828241 * 88131655495695732688444055766404574450033998864237 := rfl
  have hBridge23 : ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH3) = N3.frac (53652560748304295664771359737868106827075566082453470166168927208436935) (94287154564003268882142283693614410572535082711198432843829985999482517117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94287154564003268882142283693614410572535082711198432843829985999482517117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471435772820016344410711418468072052862675413555992164219149929997412585585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 94287154564003268882142283693614410572535082711198432843829985999482517117 + (53652560748304295664771359737868106827075566082453470166168927208436935 : Int) * 5) * (471435772820016344410711418468072052862675413555992164219149929997412585585 : Int) = (94555417367744790360466140492303751106670460541610700194660830635524701792 : Int) * 5 * 94287154564003268882142283693614410572535082711198432843829985999482517117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH3)) = N3.frac (94555417367744790360466140492303751106670460541610700194660830635524701792) (471435772820016344410711418468072052862675413555992164219149929997412585585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471435772820016344410711418468072052862675413555992164219149929997412585585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471435772820016344410711418468072052862675413555992164219149929997412585585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94555417367744790360466140492303751106670460541610700194660830635524701792 : Int) * 471435772820016344410711418468072052862675413555992164219149929997412585585 = (94555417367744790360466140492303751106670460541610700194660830635524701792 : Int) * 471435772820016344410711418468072052862675413555992164219149929997412585585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH3)) = q11EdgeS003G025082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 2 3 q11EdgeS003G025082P02LogH3 q11EdgeS003G025082P02LogH2 q11EdgeS003G025082P02LogH3_exact hBridge32
theorem q11EdgeS003G025082P02LogH1_exact : hsum (q11EdgeS003G025082P02LogY ^ 2) 1 5 = q11EdgeS003G025082P02LogH1 := by
  have hBridge1 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt2 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge6 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge8 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogH1 = N3.frac (505567995837685587747821178545220166387069919156768748157996528440342565269614875825780612961907169) (1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P02LogH2 = N3.frac (94555417367744790360466140492303751106670460541610700194660830635524701792) (471435772820016344410711418468072052862675413555992164219149929997412585585) := rfl
  have hInt19 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471435772820016344410711418468072052862675413555992164219149929997412585585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504362902624155574172377105502885837273578782646703040616742243040723123034070374922861649737505985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4248278406736396777809 : Int) * (94555417367744790360466140492303751106670460541610700194660830635524701792 : Int) * (504362902624155574172377105502885837273578782646703040616742243040723123034070374922861649737505985 : Int) = (401697737843337858481357680778109704497045503355235847084761799873147411848166967639654408133728 : Int) * 1069844359937255064828241 * 471435772820016344410711418468072052862675413555992164219149929997412585585 := rfl
  have hBridge23 : ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH2) = N3.frac (401697737843337858481357680778109704497045503355235847084761799873147411848166967639654408133728) (504362902624155574172377105502885837273578782646703040616742243040723123034070374922861649737505985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504362902624155574172377105502885837273578782646703040616742243040723123034070374922861649737505985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504362902624155574172377105502885837273578782646703040616742243040723123034070374922861649737505985 + (401697737843337858481357680778109704497045503355235847084761799873147411848166967639654408133728 : Int) * 3) * (1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955 : Int) = (505567995837685587747821178545220166387069919156768748157996528440342565269614875825780612961907169 : Int) * 3 * 504362902624155574172377105502885837273578782646703040616742243040723123034070374922861649737505985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH2)) = N3.frac (505567995837685587747821178545220166387069919156768748157996528440342565269614875825780612961907169) (1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (505567995837685587747821178545220166387069919156768748157996528440342565269614875825780612961907169 : Int) * 1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955 = (505567995837685587747821178545220166387069919156768748157996528440342565269614875825780612961907169 : Int) * 1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH2)) = q11EdgeS003G025082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 1 4 q11EdgeS003G025082P02LogH2 q11EdgeS003G025082P02LogH1 q11EdgeS003G025082P02LogH2_exact hBridge32
theorem q11EdgeS003G025082P02LogH0_exact : hsum (q11EdgeS003G025082P02LogY ^ 2) 0 6 = q11EdgeS003G025082P02LogH0 := by
  have hBridge1 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt2 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge6 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge8 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P02LogH0 = N3.frac (540305737933987235231534712884549113577315652589983604652881183099942554470570215070192902636807444904705086476103393593292) (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P02LogH1 = N3.frac (505567995837685587747821178545220166387069919156768748157996528440342565269614875825780612961907169) (1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955) := rfl
  have hInt19 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4248278406736396777809 : Int) * (505567995837685587747821178545220166387069919156768748157996528440342565269614875825780612961907169 : Int) * (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 : Int) = (715931199951412068848237492317554390839648395963930513027701185490590475619342246085242954010664139358860664303659070907 : Int) * 1069844359937255064828241 * 1513088707872466722517131316508657511820736347940109121850226729122169369102211124768584949212517955 := rfl
  have hBridge23 : ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH1) = N3.frac (715931199951412068848237492317554390839648395963930513027701185490590475619342246085242954010664139358860664303659070907) (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 + (715931199951412068848237492317554390839648395963930513027701185490590475619342246085242954010664139358860664303659070907 : Int) * 1) * (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 : Int) = (540305737933987235231534712884549113577315652589983604652881183099942554470570215070192902636807444904705086476103393593292 : Int) * 1 * 539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH1)) = N3.frac (540305737933987235231534712884549113577315652589983604652881183099942554470570215070192902636807444904705086476103393593292) (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (540305737933987235231534712884549113577315652589983604652881183099942554470570215070192902636807444904705086476103393593292 : Int) * 539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 = (540305737933987235231534712884549113577315652589983604652881183099942554470570215070192902636807444904705086476103393593292 : Int) * 539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P02LogY ^ 2) * q11EdgeS003G025082P02LogH1)) = q11EdgeS003G025082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 0 5 q11EdgeS003G025082P02LogH1 q11EdgeS003G025082P02LogH0 q11EdgeS003G025082P02LogH1_exact hBridge32
theorem q11EdgeS003G025082P02LogP0_exact : (q11EdgeS003G025082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P02LogP0 := by
  have hBridge1 : q11EdgeS003G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P02LogP1_exact : (q11EdgeS003G025082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P02LogP1 := by
  have hBridge1 : q11EdgeS003G025082P02LogP1 = N3.frac (4248278406736396777809) (1069844359937255064828241) := rfl
  have hBridge2 : q11EdgeS003G025082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt4 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge8 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge10 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4248278406736396777809 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1 * 1069844359937255064828241 := rfl
  have hBridge15 : (q11EdgeS003G025082P02LogP0 * (q11EdgeS003G025082P02LogY ^ 2)) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4248278406736396777809 : Int) * 1069844359937255064828241 = (4248278406736396777809 : Int) * 1069844359937255064828241 := rfl
  have hBridge19 : (q11EdgeS003G025082P02LogP0 * (q11EdgeS003G025082P02LogY ^ 2)) = q11EdgeS003G025082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 0 q11EdgeS003G025082P02LogP0 q11EdgeS003G025082P02LogP1 q11EdgeS003G025082P02LogP0_exact hBridge19
theorem q11EdgeS003G025082P02LogP2_exact : (q11EdgeS003G025082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P02LogP2 := by
  have hBridge1 : q11EdgeS003G025082P02LogP2 = N3.frac (18047869421142737895370189599275477714840481) (1144566954489554969979792932031228239610831154081) := rfl
  have hBridge2 : q11EdgeS003G025082P02LogP1 = N3.frac (4248278406736396777809) (1069844359937255064828241) := rfl
  have hBridge3 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt4 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge8 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge10 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge9.trans hBridge8
  have hInt11 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1144566954489554969979792932031228239610831154081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4248278406736396777809 : Int) * (4248278406736396777809 : Int) * (1144566954489554969979792932031228239610831154081 : Int) = (18047869421142737895370189599275477714840481 : Int) * 1069844359937255064828241 * 1069844359937255064828241 := rfl
  have hBridge15 : (q11EdgeS003G025082P02LogP1 * (q11EdgeS003G025082P02LogY ^ 2)) = N3.frac (18047869421142737895370189599275477714840481) (1144566954489554969979792932031228239610831154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1144566954489554969979792932031228239610831154081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1144566954489554969979792932031228239610831154081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18047869421142737895370189599275477714840481 : Int) * 1144566954489554969979792932031228239610831154081 = (18047869421142737895370189599275477714840481 : Int) * 1144566954489554969979792932031228239610831154081 := rfl
  have hBridge19 : (q11EdgeS003G025082P02LogP1 * (q11EdgeS003G025082P02LogY ^ 2)) = q11EdgeS003G025082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 1 q11EdgeS003G025082P02LogP1 q11EdgeS003G025082P02LogP2 q11EdgeS003G025082P02LogP1_exact hBridge19
theorem q11EdgeS003G025082P02LogP3_exact : (q11EdgeS003G025082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P02LogP3 := by
  have hBridge1 : q11EdgeS003G025082P02LogP3 = N3.frac (76672373949438806132666158055538651021430907877111002748835686129) (1224508500831211284183666021994992345097858217028551075893895922071201521) := rfl
  have hBridge2 : q11EdgeS003G025082P02LogP2 = N3.frac (18047869421142737895370189599275477714840481) (1144566954489554969979792932031228239610831154081) := rfl
  have hBridge3 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt4 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge8 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge10 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge9.trans hBridge8
  have hInt11 : (1144566954489554969979792932031228239610831154081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1224508500831211284183666021994992345097858217028551075893895922071201521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18047869421142737895370189599275477714840481 : Int) * (4248278406736396777809 : Int) * (1224508500831211284183666021994992345097858217028551075893895922071201521 : Int) = (76672373949438806132666158055538651021430907877111002748835686129 : Int) * 1144566954489554969979792932031228239610831154081 * 1069844359937255064828241 := rfl
  have hBridge15 : (q11EdgeS003G025082P02LogP2 * (q11EdgeS003G025082P02LogY ^ 2)) = N3.frac (76672373949438806132666158055538651021430907877111002748835686129) (1224508500831211284183666021994992345097858217028551075893895922071201521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1224508500831211284183666021994992345097858217028551075893895922071201521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1224508500831211284183666021994992345097858217028551075893895922071201521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76672373949438806132666158055538651021430907877111002748835686129 : Int) * 1224508500831211284183666021994992345097858217028551075893895922071201521 = (76672373949438806132666158055538651021430907877111002748835686129 : Int) * 1224508500831211284183666021994992345097858217028551075893895922071201521 := rfl
  have hBridge19 : (q11EdgeS003G025082P02LogP2 * (q11EdgeS003G025082P02LogY ^ 2)) = q11EdgeS003G025082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 2 q11EdgeS003G025082P02LogP2 q11EdgeS003G025082P02LogP3 q11EdgeS003G025082P02LogP2_exact hBridge19
theorem q11EdgeS003G025082P02LogP4_exact : (q11EdgeS003G025082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P02LogP4 := by
  have hBridge1 : q11EdgeS003G025082P02LogP4 = N3.frac (325725590642619105035159458794246987203112940633346221808111345992087971365787276311361) (1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561) := rfl
  have hBridge2 : q11EdgeS003G025082P02LogP3 = N3.frac (76672373949438806132666158055538651021430907877111002748835686129) (1224508500831211284183666021994992345097858217028551075893895922071201521) := rfl
  have hBridge3 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt4 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge8 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge10 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge9.trans hBridge8
  have hInt11 : (1224508500831211284183666021994992345097858217028551075893895922071201521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76672373949438806132666158055538651021430907877111002748835686129 : Int) * (4248278406736396777809 : Int) * (1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561 : Int) = (325725590642619105035159458794246987203112940633346221808111345992087971365787276311361 : Int) * 1224508500831211284183666021994992345097858217028551075893895922071201521 * 1069844359937255064828241 := rfl
  have hBridge15 : (q11EdgeS003G025082P02LogP3 * (q11EdgeS003G025082P02LogY ^ 2)) = N3.frac (325725590642619105035159458794246987203112940633346221808111345992087971365787276311361) (1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (325725590642619105035159458794246987203112940633346221808111345992087971365787276311361 : Int) * 1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561 = (325725590642619105035159458794246987203112940633346221808111345992087971365787276311361 : Int) * 1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561 := rfl
  have hBridge19 : (q11EdgeS003G025082P02LogP3 * (q11EdgeS003G025082P02LogY ^ 2)) = q11EdgeS003G025082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 3 q11EdgeS003G025082P02LogP3 q11EdgeS003G025082P02LogP4 q11EdgeS003G025082P02LogP3_exact hBridge19
theorem q11EdgeS003G025082P02LogP5_exact : (q11EdgeS003G025082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P02LogP5 := by
  have hBridge1 : q11EdgeS003G025082P02LogP5 = N3.frac (1383772993248497682603071870178641025876134831354683144125792572258779376694087941664943475948782595419388049) (1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201) := rfl
  have hBridge2 : q11EdgeS003G025082P02LogP4 = N3.frac (325725590642619105035159458794246987203112940633346221808111345992087971365787276311361) (1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561) := rfl
  have hBridge3 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt4 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge8 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge10 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge9.trans hBridge8
  have hInt11 : (1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (325725590642619105035159458794246987203112940633346221808111345992087971365787276311361 : Int) * (4248278406736396777809 : Int) * (1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201 : Int) = (1383772993248497682603071870178641025876134831354683144125792572258779376694087941664943475948782595419388049 : Int) * 1310033513309494997850330144163339837074230604277150754848681150755124994893689285513926362954561 * 1069844359937255064828241 := rfl
  have hBridge15 : (q11EdgeS003G025082P02LogP4 * (q11EdgeS003G025082P02LogY ^ 2)) = N3.frac (1383772993248497682603071870178641025876134831354683144125792572258779376694087941664943475948782595419388049) (1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1383772993248497682603071870178641025876134831354683144125792572258779376694087941664943475948782595419388049 : Int) * 1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201 = (1383772993248497682603071870178641025876134831354683144125792572258779376694087941664943475948782595419388049 : Int) * 1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201 := rfl
  have hBridge19 : (q11EdgeS003G025082P02LogP4 * (q11EdgeS003G025082P02LogY ^ 2)) = q11EdgeS003G025082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 4 q11EdgeS003G025082P02LogP4 q11EdgeS003G025082P02LogP5 q11EdgeS003G025082P02LogP4_exact hBridge19
theorem q11EdgeS003G025082P02LogP6_exact : (q11EdgeS003G025082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P02LogP6 := by
  have hBridge1 : q11EdgeS003G025082P02LogP6 = N3.frac (5878652927042582470390980900444861753380069643458232009122610622118565866307304404349114847025938996491620554684267336290203004641) (1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441) := rfl
  have hBridge2 : q11EdgeS003G025082P02LogP5 = N3.frac (1383772993248497682603071870178641025876134831354683144125792572258779376694087941664943475948782595419388049) (1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201) := rfl
  have hBridge3 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hInt4 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge8 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge10 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge9.trans hBridge8
  have hInt11 : (1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1383772993248497682603071870178641025876134831354683144125792572258779376694087941664943475948782595419388049 : Int) * (4248278406736396777809 : Int) * (1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441 : Int) = (5878652927042582470390980900444861753380069643458232009122610622118565866307304404349114847025938996491620554684267336290203004641 : Int) * 1401531965542950190032951884135666387497340270633817335428190862115459646740132137205474440734537092897003183926752557201 * 1069844359937255064828241 := rfl
  have hBridge15 : (q11EdgeS003G025082P02LogP5 * (q11EdgeS003G025082P02LogY ^ 2)) = N3.frac (5878652927042582470390980900444861753380069643458232009122610622118565866307304404349114847025938996491620554684267336290203004641) (1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5878652927042582470390980900444861753380069643458232009122610622118565866307304404349114847025938996491620554684267336290203004641 : Int) * 1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441 = (5878652927042582470390980900444861753380069643458232009122610622118565866307304404349114847025938996491620554684267336290203004641 : Int) * 1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441 := rfl
  have hBridge19 : (q11EdgeS003G025082P02LogP5 * (q11EdgeS003G025082P02LogY ^ 2)) = q11EdgeS003G025082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02LogY ^ 2) 5 q11EdgeS003G025082P02LogP5 q11EdgeS003G025082P02LogP6 q11EdgeS003G025082P02LogP5_exact hBridge19
def q11EdgeS003G025082P02LogPositive : QI := ⟨((1385490744783 : Rat) / 1099511627776), ((1385490744785 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P02LogPositive_exact : logPos q11EdgeS003G025082P02LogArgument q11EdgeS003G025082P02LogK = q11EdgeS003G025082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P02LogArgument q11EdgeS003G025082P02LogK q11EdgeS003G025082P02LogDown q11EdgeS003G025082P02LogUp q11EdgeS003G025082P02LogY q11EdgeS003G025082P02LogH0 q11EdgeS003G025082P02LogP6 q11EdgeS003G025082P02LogPositive
    q11EdgeS003G025082P02LogDown_exact q11EdgeS003G025082P02LogUp_exact q11EdgeS003G025082P02LogY_exact q11EdgeS003G025082P02LogH0_exact q11EdgeS003G025082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P02LogDown = N3.frac (484576995191) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082P02LogUp = N3.frac (969153990383) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P02LogY = N3.frac (-65178818697) (1034332809079) := rfl
  have hBridge7 : q11EdgeS003G025082P02LogH0 = N3.frac (540305737933987235231534712884549113577315652589983604652881183099942554470570215070192902636807444904705086476103393593292) (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385) := rfl
  have hBridge8 : q11EdgeS003G025082P02LogP6 = N3.frac (5878652927042582470390980900444861753380069643458232009122610622118565866307304404349114847025938996491620554684267336290203004641) (1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (484576995191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484576995190 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1034332809079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034332809078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-65178818697 : Int) * 1 < (0 : Int) * 1034332809079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65178818696 rfl
  have hBridge16 : q11EdgeS003G025082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G025082P02LogY) = N3.frac (65178818697) (1034332809079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-65178818697) (1034332809079))
  have hInt18 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-65178818697 : Int) * (540305737933987235231534712884549113577315652589983604652881183099942554470570215070192902636807444904705086476103393593292 : Int) * (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 : Int) = (-35216489733748149359468491868163976566447918012102779845872668251954016188952342870268400329780645690343589273679649714043610623380524 : Int) * 1034332809079 * 539589806734035823162686475392231559186476004194019674139853481914451963994950872824107659682796780765346225811799734522385 := rfl
  have hBridge22 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0) = N3.frac (-35216489733748149359468491868163976566447918012102779845872668251954016188952342870268400329780645690343589273679649714043610623380524) (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-35216489733748149359468491868163976566447918012102779845872668251954016188952342870268400329780645690343589273679649714043610623380524 : Int) * (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 : Int) = (-70432979467496298718936983736327953132895836024205559691745336503908032377904685740536800659561291380687178547359299428087221246761048 : Int) * 1 * 558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) = N3.frac (-70432979467496298718936983736327953132895836024205559691745336503908032377904685740536800659561291380687178547359299428087221246761048) (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1550900405885445776700568572604679956490996288883420248538904158738244402710672905006219608837258802658982686672634569676404246701292306351918264428410130839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65178818697 : Int) * (5878652927042582470390980900444861753380069643458232009122610622118565866307304404349114847025938996491620554684267336290203004641 : Int) * (1550900405885445776700568572604679956490996288883420248538904158738244402710672905006219608837258802658982686672634569676404246701292306351918264428410130839 : Int) = (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777 : Int) * 1034332809079 * 1499421068607900566248541409142369363987514302205999750574121233780653307345683640328101205239191834864329950611044093427893732529264380592713441 := rfl
  have hBridge32 : ((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) = N3.frac (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777) (1550900405885445776700568572604679956490996288883420248538904158738244402710672905006219608837258802658982686672634569676404246701292306351918264428410130839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1034332809079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-65178818697 : Int) * (-65178818697 : Int) * (1069844359937255064828241 : Int) = (4248278406736396777809 : Int) * 1034332809079 * 1034332809079 := rfl
  have hBridge37 : (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) = N3.frac (4248278406736396777809) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G025082P02LogY ^ 2) = (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogY) := pow_two q11EdgeS003G025082P02LogY
  have hBridge39 : (q11EdgeS003G025082P02LogY ^ 2) = N3.frac (4248278406736396777809) (1069844359937255064828241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1069844359937255064828241 - (4248278406736396777809 : Int) * 1) * (1069844359937255064828241 : Int) = (1065596081530518668050432 : Int) * 1 * 1069844359937255064828241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2)) = N3.frac (1065596081530518668050432) (1069844359937255064828241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1550900405885445776700568572604679956490996288883420248538904158738244402710672905006219608837258802658982686672634569676404246701292306351918264428410130839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1069844359937255064828241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1544741886990502713643008600711595790191589062925643578738620496168526710987003282882731748615388386485699259242007770945026254278703036317587704933125193728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1065596081530518668050432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777 : Int) * 1069844359937255064828241 * (1544741886990502713643008600711595790191589062925643578738620496168526710987003282882731748615388386485699259242007770945026254278703036317587704933125193728 : Int) = (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777 : Int) * 1550900405885445776700568572604679956490996288883420248538904158738244402710672905006219608837258802658982686672634569676404246701292306351918264428410130839 * (1065596081530518668050432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))) = N3.frac (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777) (1544741886990502713643008600711595790191589062925643578738620496168526710987003282882731748615388386485699259242007770945026254278703036317587704933125193728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1544741886990502713643008600711595790191589062925643578738620496168526710987003282882731748615388386485699259242007770945026254278703036317587704933125193728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777 : Int) * (772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864 : Int) = (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777 : Int) * 1 * 1544741886990502713643008600711595790191589062925643578738620496168526710987003282882731748615388386485699259242007770945026254278703036317587704933125193728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2)))) = N3.frac (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777) (772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G025082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G025082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G025082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G025082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((969153990383 : Int) * 549755813888 - (484576995191 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G025082P02LogUp - q11EdgeS003G025082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (969153990382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (484576995191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (969153990382 : Int) = (1 : Int) * 1099511627776 * (484576995191 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G025082P02LogUp - q11EdgeS003G025082P02LogDown) / q11EdgeS003G025082P02LogDown) = N3.frac (1) (969153990382) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-70432979467496298718936983736327953132895836024205559691745336503908032377904685740536800659561291380687178547359299428087221246761048 : Int) * 772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864 - (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777 : Int) * 558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415) * (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) = (-37526553465541914143418592037886292226330840382715025878118971674462743579382551750489592522174540014664972215567680928144922454122856922565610096429959105513 : Int) * 558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 * 772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) = N3.frac (-37526553465541914143418592037886292226330840382715025878118971674462743579382551750489592522174540014664972215567680928144922454122856922565610096429959105513) (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G025082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37526553465541914143418592037886292226330840382715025878118971674462743579382551750489592522174540014664972215567680928144922454122856922565610096429959105513 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640) * (28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 : Int) = (35734733366363523793881943935941808220072290095518614582036994051839318224632395226574798109343828081616574110355522316942153622774824042089537768898022560535361271849333351 : Int) * 297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) + ((q11EdgeS003G025082P02LogK : Rat) * L2.lo)) = N3.frac (35734733366363523793881943935941808220072290095518614582036994051839318224632395226574798109343828081616574110355522316942153622774824042089537768898022560535361271849333351) (28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-70432979467496298718936983736327953132895836024205559691745336503908032377904685740536800659561291380687178547359299428087221246761048 : Int) * 772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864 + (383163653314296851236284114814085450868789086224197536214764687782392382637696534657860534906734567508509455213484434790338270216820388572777 : Int) * 558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415) * (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) = (-37526553465541619107405540029310840287562433536917856910522579042359858210572959308354961495842853462053094029950699375864408071108068362097543144730758067223 : Int) * 558115440549609983610477596108608476947783773404827754885666865054054222685706103260762157511227748340118677281929476593124929456733415 * 772370943495251356821504300355797895095794531462821789369310248084263355493501641441365874307694193242849629621003885472513127139351518158793852466562596864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) = N3.frac (-37526553465541619107405540029310840287562433536917856910522579042359858210572959308354961495842853462053094029950699375864408071108068362097543144730758067223) (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (969153990382 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-37526553465541619107405540029310840287562433536917856910522579042359858210572959308354961495842853462053094029950699375864408071108068362097543144730758067223 : Int) * 969153990382 + (1 : Int) * 297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640) * (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) = (-37526553465234791899142729514730091835949355742030291956096568191064236654789534264048297943820764191455318166663847791392770916068597121078794080485587399703 : Int) * 297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 * 969153990382 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) + ((q11EdgeS003G025082P02LogUp - q11EdgeS003G025082P02LogDown) / q11EdgeS003G025082P02LogDown)) = N3.frac (-37526553465234791899142729514730091835949355742030291956096568191064236654789534264048297943820764191455318166663847791392770916068597121078794080485587399703) (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G025082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-37526553465234791899142729514730091835949355742030291956096568191064236654789534264048297943820764191455318166663847791392770916068597121078794080485587399703 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640) * (28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 : Int) = (35734733366392813253574955043352958573993612245935818323229446031726792256310345740172875631820384104939586059143283782543993236962296651924270885414295331874040706282245529 : Int) * 297362813245671772376279155636982189611880894613186388907184445512441391864998131954925861608462264398497107404086495906917553948650334491135633199626599792640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) + ((q11EdgeS003G025082P02LogUp - q11EdgeS003G025082P02LogDown) / q11EdgeS003G025082P02LogDown)) + ((q11EdgeS003G025082P02LogK : Rat) * L2.hi)) = N3.frac (35734733366392813253574955043352958573993612245935818323229446031726792256310345740172875631820384104939586059143283782543993236962296651924270885414295331874040706282245529) (28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1385490744783 : Int) * 28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 ≤ (35734733366363523793881943935941808220072290095518614582036994051839318224632395226574798109343828081616574110355522316942153622774824042089537768898022560535361271849333351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19969557427497888098651410776169850980036033437078751989139445876242190505504971560627834089462762752109202881682541366810640023248396620511439315457258019290158578454757376 rfl
  have hInt115 : (35734733366363523793881943935941808220072290095518614582036994051839318224632395226574798109343828081616574110355522316942153622774824042089537768898022560535361271849333351 : Int) * 1099511627776 < ((1385490744783 : Int)+1) * 28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8389170337172652937599576814332143115945649780273770756678162529103858981131965767226881411222191356939364642663476080367013666007349695552978828733205980709841421545242623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) + ((q11EdgeS003G025082P02LogK : Rat) * L2.lo))) = N3.frac (1385490744783) 1099511627776 := root129_rdn_cert (1385490744783 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1385490744785 : Int)-1) * 28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 < (35734733366392813253574955043352958573993612245935818323229446031726792256310345740172875631820384104939586059143283782543993236962296651924270885414295331874040706282245529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23814931166569531022882726118379279123358753212476128934112423354048898832665473595208458591120097093790194348422629614980819200795005587787566378284857562876490879288213503 rfl
  have hInt119 : (35734733366392813253574955043352958573993612245935818323229446031726792256310345740172875631820384104939586059143283782543993236962296651924270885414295331874040706282245529 : Int) * 1099511627776 ≤ (1385490744785 : Int) * 28358727764670541036250987590501994095981683217352522745817608405346049486636937327854715500684954109048567524346017447177653689255746316064418144190464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4543796598101010013368261472122714972622930004876393811705185051297150653971463732646256909564857015258373175923387832196834488460740728276851765905606437123509120711786496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) + ((q11EdgeS003G025082P02LogUp - q11EdgeS003G025082P02LogDown) / q11EdgeS003G025082P02LogDown)) + ((q11EdgeS003G025082P02LogK : Rat) * L2.hi))) = N3.frac (1385490744785) 1099511627776 := root129_rup_cert (1385490744785 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G025082P02LogPositive.lo = N3.frac (1385490744783) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G025082P02LogPositive.hi = N3.frac (1385490744785) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1385490744783 : Int) * 1099511627776 = (1385490744783 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) + ((q11EdgeS003G025082P02LogK : Rat) * L2.lo))) = q11EdgeS003G025082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1385490744785 : Int) * 1099511627776 = (1385490744785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G025082P02LogY * q11EdgeS003G025082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082P02LogY) * q11EdgeS003G025082P02LogP6) / ((1 : Rat) - (q11EdgeS003G025082P02LogY ^ 2))))) + ((q11EdgeS003G025082P02LogUp - q11EdgeS003G025082P02LogDown) / q11EdgeS003G025082P02LogDown)) + ((q11EdgeS003G025082P02LogK : Rat) * L2.hi))) = q11EdgeS003G025082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G025082P02LogValue : QI := ⟨((1385490744783 : Rat) / 1099511627776), ((1385490744785 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P02LogValue_exact : logI q11EdgeS003G025082P02LogArgument = q11EdgeS003G025082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P02LogArgument q11EdgeS003G025082P02LogK q11EdgeS003G025082P02LogPositive q11EdgeS003G025082P02LogValue q11EdgeS003G025082P02LogK_exact q11EdgeS003G025082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P02LogArgument = N3.frac (92585881060137782273293583475665469332118521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (92585881060137782273293583475665469332118521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92585881060137782273293583475665469332118520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P02LogPositive.lo = N3.frac (1385490744783) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082P02LogPositive.hi = N3.frac (1385490744785) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082P02LogValue.lo = N3.frac (1385490744783) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082P02LogValue.hi = N3.frac (1385490744785) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1385490744783 : Int) * 1099511627776 = (1385490744783 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082P02LogPositive.lo = q11EdgeS003G025082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1385490744785 : Int) * 1099511627776 = (1385490744785 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082P02LogPositive.hi = q11EdgeS003G025082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P02AtanMagnitude : Rat := ((9451093002979059873461 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082P02AtanReduced : Rat := ((1806300669650000000000 : Rat) / 9451093002979059873461)
def q11EdgeS003G025082P02AtanRatio : Rat := ((-2225890324379059873461 : Rat) / 39610672681566239493844)
def q11EdgeS003G025082P02AtanDown : Rat := ((-61786183575 : Rat) / 1099511627776)
def q11EdgeS003G025082P02AtanUp : Rat := ((-30893091787 : Rat) / 549755813888)
def q11EdgeS003G025082P02AtanIndex : Nat := 1
theorem q11EdgeS003G025082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P02AtanArgument = q11EdgeS003G025082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P02AtanArgument = N3.frac (9451093002979059873461) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (9451093002979059873461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9451093002979059873461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P02AtanMagnitude = N3.frac (9451093002979059873461) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9451093002979059873461 : Int) * 1806300669650000000000 = (9451093002979059873461 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082P02AtanArgument = q11EdgeS003G025082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P02AtanMagnitude = q11EdgeS003G025082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P02AtanMagnitude = N3.frac (9451093002979059873461) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (9451093002979059873461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7644792333329059873460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (9451093002979059873461 : Int) = (1806300669650000000000 : Int) * 1 * (9451093002979059873461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P02AtanMagnitude) = N3.frac (1806300669650000000000) (9451093002979059873461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P02AtanReduced = N3.frac (1806300669650000000000) (9451093002979059873461) := rfl
  have hInt14 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 9451093002979059873461 = (1806300669650000000000 : Int) * 9451093002979059873461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P02AtanMagnitude) = q11EdgeS003G025082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P02AtanIndex_exact : atIdx q11EdgeS003G025082P02AtanReduced = q11EdgeS003G025082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P02AtanReduced = N3.frac (1806300669650000000000) (9451093002979059873461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9451093002979059873461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9451093002979059873460 rfl
  have hInt12 : (1 : Int) * 9451093002979059873461 ≤ (1806300669650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4999312354220940126539 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9451093002979059873461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9451093002979059873460 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1806300669650000000000 : Int) * 8 < (3 : Int) * 9451093002979059873461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13902873651737179620382 rfl
  have hBridge25 : q11EdgeS003G025082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P02AtanIndex]
theorem q11EdgeS003G025082P02AtanRatio_exact : (q11EdgeS003G025082P02AtanReduced - (q11EdgeS003G025082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P02AtanReduced * ((q11EdgeS003G025082P02AtanIndex : Rat) / 4)) = q11EdgeS003G025082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P02AtanReduced = N3.frac (1806300669650000000000) (9451093002979059873461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37804372011916239493844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 4 - (1 : Int) * 9451093002979059873461) * (37804372011916239493844 : Int) = (-2225890324379059873461 : Int) * 9451093002979059873461 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P02AtanReduced - ((q11EdgeS003G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2225890324379059873461) (37804372011916239493844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (1 : Int) * (9451093002979059873461 : Int) = (451575167412500000000 : Int) * 9451093002979059873461 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P02AtanReduced * ((q11EdgeS003G025082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (451575167412500000000) (9451093002979059873461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9451093002979059873461 + (451575167412500000000 : Int) * 1) * (9451093002979059873461 : Int) = (9902668170391559873461 : Int) * 1 * 9451093002979059873461 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P02AtanReduced * ((q11EdgeS003G025082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9902668170391559873461) (9451093002979059873461) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37804372011916239493844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9451093002979059873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39610672681566239493844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9902668170391559873461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2225890324379059873461 : Int) * 9451093002979059873461 * (39610672681566239493844 : Int) = (-2225890324379059873461 : Int) * 37804372011916239493844 * (9902668170391559873461 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P02AtanReduced - ((q11EdgeS003G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P02AtanReduced * ((q11EdgeS003G025082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2225890324379059873461) (39610672681566239493844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P02AtanRatio = N3.frac (-2225890324379059873461) (39610672681566239493844) := rfl
  have hInt35 : (39610672681566239493844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (39610672681566239493844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2225890324379059873461 : Int) * 39610672681566239493844 = (-2225890324379059873461 : Int) * 39610672681566239493844 := rfl
  have hBridge38 : ((q11EdgeS003G025082P02AtanReduced - ((q11EdgeS003G025082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P02AtanReduced * ((q11EdgeS003G025082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P02AtanDown_exact : rdn q11EdgeS003G025082P02AtanRatio = q11EdgeS003G025082P02AtanDown := by
  have hBridge1 : q11EdgeS003G025082P02AtanRatio = N3.frac (-2225890324379059873461) (39610672681566239493844) := rfl
  have hInt2 : 0 < (39610672681566239493844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-61786183575 : Int) * 39610672681566239493844 ≤ (-2225890324379059873461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23620413971391773559564 rfl
  have hInt4 : (-2225890324379059873461 : Int) * 1099511627776 < ((-61786183575 : Int)+1) * 39610672681566239493844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15990258710174465934279 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P02AtanRatio) = N3.frac (-61786183575) 1099511627776 := root129_rdn_cert (-61786183575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61786183575 : Int) * 1099511627776 = (-61786183575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P02AtanRatio) = q11EdgeS003G025082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P02AtanUp_exact : rup q11EdgeS003G025082P02AtanRatio = q11EdgeS003G025082P02AtanUp := by
  have hBridge1 : q11EdgeS003G025082P02AtanRatio = N3.frac (-2225890324379059873461) (39610672681566239493844) := rfl
  have hInt2 : 0 < (39610672681566239493844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-61786183574 : Int)-1) * 39610672681566239493844 < (-2225890324379059873461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23620413971391773559563 rfl
  have hInt4 : (-2225890324379059873461 : Int) * 1099511627776 ≤ (-61786183574 : Int) * 39610672681566239493844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15990258710174465934280 rfl
  have hBridge5 : (rup q11EdgeS003G025082P02AtanRatio) = N3.frac (-61786183574) 1099511627776 := root129_rup_cert (-61786183574 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P02AtanUp = N3.frac (-30893091787) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-61786183574 : Int) * 549755813888 = (-30893091787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P02AtanRatio) = q11EdgeS003G025082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P02AtanH0 : Rat := ((198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G025082P02AtanH1 : Rat := ((164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G025082P02AtanH2 : Rat := ((135741112565984285566737431649379364567908440662245220747994538999269100877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G025082P02AtanH3 : Rat := ((16037135164863249399662509515928277038827989787111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G025082P02AtanH4 : Rat := ((13263826223434048523742311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G025082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P02AtanP1 : Rat := ((3817532480763599780625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G025082P02AtanP2 : Rat := ((14573554241685084329096709024970548125390625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G025082P02AtanP3 : Rat := ((55635016677802942179742964387967070827958791820634286242431640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G025082P02AtanP4 : Rat := ((212388483235337313340969307557978900981732022550782892482876327588699256347808837890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G025082P02AtanP5 : Rat := ((810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G025082P02AtanP6 : Rat := ((3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G025082P02AtanH6_exact : hsum (-q11EdgeS003G025082P02AtanDown ^ 2) 6 0 = q11EdgeS003G025082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge8 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (-3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P02AtanH5_exact : hsum (-q11EdgeS003G025082P02AtanDown ^ 2) 5 1 = q11EdgeS003G025082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge8 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (-3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3817532480763599780625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH6)) = q11EdgeS003G025082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P02AtanDown ^ 2) 5 0 q11EdgeS003G025082P02AtanH6 q11EdgeS003G025082P02AtanH5 q11EdgeS003G025082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d55894b2e81ed02a : q11EdgeS003G025082P02AtanH4 = N3.frac (13263826223434048523742311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanH4_exact : hsum (-q11EdgeS003G025082P02AtanDown ^ 2) 4 2 = q11EdgeS003G025082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge8 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (-3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P02AtanH4 = N3.frac (13263826223434048523742311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d55894b2e81ed02a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3817532480763599780625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3817532480763599780625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH5) = N3.frac (-3817532480763599780625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3817532480763599780625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263826223434048523742311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH5)) = N3.frac (13263826223434048523742311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263826223434048523742311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263826223434048523742311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH5)) = q11EdgeS003G025082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P02AtanDown ^ 2) 4 1 q11EdgeS003G025082P02AtanH5 q11EdgeS003G025082P02AtanH4 q11EdgeS003G025082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9aebf7787d0fc6bf : q11EdgeS003G025082P02AtanH3 = N3.frac (16037135164863249399662509515928277038827989787111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanH3_exact : hsum (-q11EdgeS003G025082P02AtanDown ^ 2) 3 3 = q11EdgeS003G025082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge8 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (-3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P02AtanH3 = N3.frac (16037135164863249399662509515928277038827989787111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9aebf7787d0fc6bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P02AtanH4 = N3.frac (13263826223434048523742311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d55894b2e81ed02a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3817532480763599780625 : Int) * (13263826223434048523742311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5626120825240385796860520564405168198181169375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH4) = N3.frac (-5626120825240385796860520564405168198181169375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5626120825240385796860520564405168198181169375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16037135164863249399662509515928277038827989787111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH4)) = N3.frac (16037135164863249399662509515928277038827989787111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16037135164863249399662509515928277038827989787111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16037135164863249399662509515928277038827989787111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH4)) = q11EdgeS003G025082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P02AtanDown ^ 2) 3 2 q11EdgeS003G025082P02AtanH4 q11EdgeS003G025082P02AtanH3 q11EdgeS003G025082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7bd224953c82ed51 : q11EdgeS003G025082P02AtanH2 = N3.frac (135741112565984285566737431649379364567908440662245220747994538999269100877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanH2_exact : hsum (-q11EdgeS003G025082P02AtanDown ^ 2) 2 4 = q11EdgeS003G025082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge8 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (-3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P02AtanH2 = N3.frac (135741112565984285566737431649379364567908440662245220747994538999269100877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bd224953c82ed51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P02AtanH3 = N3.frac (16037135164863249399662509515928277038827989787111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9aebf7787d0fc6bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3817532480763599780625 : Int) * (16037135164863249399662509515928277038827989787111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-61222284390261562235295181565072230161563879435487805473827700052524375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH3) = N3.frac (-61222284390261562235295181565072230161563879435487805473827700052524375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-61222284390261562235295181565072230161563879435487805473827700052524375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135741112565984285566737431649379364567908440662245220747994538999269100877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH3)) = N3.frac (135741112565984285566737431649379364567908440662245220747994538999269100877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135741112565984285566737431649379364567908440662245220747994538999269100877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135741112565984285566737431649379364567908440662245220747994538999269100877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH3)) = q11EdgeS003G025082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P02AtanDown ^ 2) 2 3 q11EdgeS003G025082P02AtanH3 q11EdgeS003G025082P02AtanH2 q11EdgeS003G025082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_daa406c5a7f33a8c : q11EdgeS003G025082P02AtanH1 = N3.frac (164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanH1_exact : hsum (-q11EdgeS003G025082P02AtanDown ^ 2) 1 5 = q11EdgeS003G025082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge8 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (-3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P02AtanH1 = N3.frac (164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daa406c5a7f33a8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P02AtanH2 = N3.frac (135741112565984285566737431649379364567908440662245220747994538999269100877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bd224953c82ed51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3817532480763599780625 : Int) * (135741112565984285566737431649379364567908440662245220747994538999269100877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-103639221239126607419558876849848750536838730519146124627003065555091963449376775485003639021625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH2) = N3.frac (-103639221239126607419558876849848750536838730519146124627003065555091963449376775485003639021625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-103639221239126607419558876849848750536838730519146124627003065555091963449376775485003639021625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH2)) = N3.frac (164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH2)) = q11EdgeS003G025082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P02AtanDown ^ 2) 1 4 q11EdgeS003G025082P02AtanH2 q11EdgeS003G025082P02AtanH1 q11EdgeS003G025082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_101896377c3b42b0 : q11EdgeS003G025082P02AtanH0 = N3.frac (198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanH0_exact : hsum (-q11EdgeS003G025082P02AtanDown ^ 2) 0 6 = q11EdgeS003G025082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge8 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (-3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P02AtanH0 = N3.frac (198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_101896377c3b42b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P02AtanH1 = N3.frac (164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daa406c5a7f33a8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3817532480763599780625 : Int) * (164160084102192696522157994744505966572797732029904824912041194605645642994761192025313069777051477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-208895484368334954133312359258205958061314761831163310560321087915838908208273088925812113432397643869391595165510744375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH1) = N3.frac (-208895484368334954133312359258205958061314761831163310560321087915838908208273088925812113432397643869391595165510744375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-208895484368334954133312359258205958061314761831163310560321087915838908208273088925812113432397643869391595165510744375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH1)) = N3.frac (198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P02AtanDown ^ 2)) * q11EdgeS003G025082P02AtanH1)) = q11EdgeS003G025082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P02AtanDown ^ 2) 0 5 q11EdgeS003G025082P02AtanH1 q11EdgeS003G025082P02AtanH0 q11EdgeS003G025082P02AtanH1_exact hBridge33
theorem q11EdgeS003G025082P02AtanP0_exact : (q11EdgeS003G025082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e9e02efe25e8076 : q11EdgeS003G025082P02AtanP1 = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanP1_exact : (q11EdgeS003G025082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P02AtanP1 = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e9e02efe25e8076
  have hBridge2 : q11EdgeS003G025082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge10 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3817532480763599780625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P02AtanP0 * (q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3817532480763599780625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3817532480763599780625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P02AtanP0 * (q11EdgeS003G025082P02AtanDown ^ 2)) = q11EdgeS003G025082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02AtanDown ^ 2) 0 q11EdgeS003G025082P02AtanP0 q11EdgeS003G025082P02AtanP1 q11EdgeS003G025082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_281e2bd6a952c525 : q11EdgeS003G025082P02AtanP2 = N3.frac (14573554241685084329096709024970548125390625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanP2_exact : (q11EdgeS003G025082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P02AtanP2 = N3.frac (14573554241685084329096709024970548125390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_281e2bd6a952c525
  have hBridge2 : q11EdgeS003G025082P02AtanP1 = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e9e02efe25e8076
  have hBridge3 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge10 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3817532480763599780625 : Int) * (3817532480763599780625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14573554241685084329096709024970548125390625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P02AtanP1 * (q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (14573554241685084329096709024970548125390625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14573554241685084329096709024970548125390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14573554241685084329096709024970548125390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P02AtanP1 * (q11EdgeS003G025082P02AtanDown ^ 2)) = q11EdgeS003G025082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02AtanDown ^ 2) 1 q11EdgeS003G025082P02AtanP1 q11EdgeS003G025082P02AtanP2 q11EdgeS003G025082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7b9ca327643974d7 : q11EdgeS003G025082P02AtanP3 = N3.frac (55635016677802942179742964387967070827958791820634286242431640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanP3_exact : (q11EdgeS003G025082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P02AtanP3 = N3.frac (55635016677802942179742964387967070827958791820634286242431640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b9ca327643974d7
  have hBridge2 : q11EdgeS003G025082P02AtanP2 = N3.frac (14573554241685084329096709024970548125390625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_281e2bd6a952c525
  have hBridge3 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge10 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14573554241685084329096709024970548125390625 : Int) * (3817532480763599780625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (55635016677802942179742964387967070827958791820634286242431640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P02AtanP2 * (q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (55635016677802942179742964387967070827958791820634286242431640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55635016677802942179742964387967070827958791820634286242431640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (55635016677802942179742964387967070827958791820634286242431640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P02AtanP2 * (q11EdgeS003G025082P02AtanDown ^ 2)) = q11EdgeS003G025082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02AtanDown ^ 2) 2 q11EdgeS003G025082P02AtanP2 q11EdgeS003G025082P02AtanP3 q11EdgeS003G025082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_076626a2afb0b462 : q11EdgeS003G025082P02AtanP4 = N3.frac (212388483235337313340969307557978900981732022550782892482876327588699256347808837890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanP4_exact : (q11EdgeS003G025082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P02AtanP4 = N3.frac (212388483235337313340969307557978900981732022550782892482876327588699256347808837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_076626a2afb0b462
  have hBridge2 : q11EdgeS003G025082P02AtanP3 = N3.frac (55635016677802942179742964387967070827958791820634286242431640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7b9ca327643974d7
  have hBridge3 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge10 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55635016677802942179742964387967070827958791820634286242431640625 : Int) * (3817532480763599780625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (212388483235337313340969307557978900981732022550782892482876327588699256347808837890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P02AtanP3 * (q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (212388483235337313340969307557978900981732022550782892482876327588699256347808837890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212388483235337313340969307557978900981732022550782892482876327588699256347808837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (212388483235337313340969307557978900981732022550782892482876327588699256347808837890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P02AtanP3 * (q11EdgeS003G025082P02AtanDown ^ 2)) = q11EdgeS003G025082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02AtanDown ^ 2) 3 q11EdgeS003G025082P02AtanP3 q11EdgeS003G025082P02AtanP4 q11EdgeS003G025082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc796bc58578cec9 : q11EdgeS003G025082P02AtanP5 = N3.frac (810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanP5_exact : (q11EdgeS003G025082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P02AtanP5 = N3.frac (810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc796bc58578cec9
  have hBridge2 : q11EdgeS003G025082P02AtanP4 = N3.frac (212388483235337313340969307557978900981732022550782892482876327588699256347808837890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_076626a2afb0b462
  have hBridge3 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge10 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212388483235337313340969307557978900981732022550782892482876327588699256347808837890625 : Int) * (3817532480763599780625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P02AtanP4 * (q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P02AtanP4 * (q11EdgeS003G025082P02AtanDown ^ 2)) = q11EdgeS003G025082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02AtanDown ^ 2) 4 q11EdgeS003G025082P02AtanP4 q11EdgeS003G025082P02AtanP5 q11EdgeS003G025082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c62027cf642ff03b : q11EdgeS003G025082P02AtanP6 = N3.frac (3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanP6_exact : (q11EdgeS003G025082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P02AtanP6 = N3.frac (3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c62027cf642ff03b
  have hBridge2 : q11EdgeS003G025082P02AtanP5 = N3.frac (810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dc796bc58578cec9
  have hBridge3 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61786183575 : Int) * (-61786183575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3817532480763599780625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P02AtanDown ^ 2) = (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanDown) := pow_two q11EdgeS003G025082P02AtanDown
  have hBridge10 : (q11EdgeS003G025082P02AtanDown ^ 2) = N3.frac (3817532480763599780625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (810799933291015476640867709000734986728596726001735311034043594014906817375342802854803092312717437744140625 : Int) * (3817532480763599780625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P02AtanP5 * (q11EdgeS003G025082P02AtanDown ^ 2)) = N3.frac (3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P02AtanP5 * (q11EdgeS003G025082P02AtanDown ^ 2)) = q11EdgeS003G025082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P02AtanDown ^ 2) 5 q11EdgeS003G025082P02AtanP5 q11EdgeS003G025082P02AtanP6 q11EdgeS003G025082P02AtanP5_exact hBridge19
def q11EdgeS003G025082P02AtanSeries : QI := ⟨((-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075 : Rat) / (1001 * 2 ^ 520)), ((-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G025082P02AtanShifted : QI := ⟨((309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961 : Rat) / (477313995361328125 * 2 ^ 520)), ((309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G025082P02AtanPositive : QI := ⟨((2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G025082P02AtanValue : QI := ⟨((1519473208125 : Rat) / 1099511627776), ((1519473208127 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_70da1ce8352dcbba : q11EdgeS003G025082P02AtanSeries.lo = N3.frac (-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edb82e488a32df57 : q11EdgeS003G025082P02AtanSeries.hi = N3.frac (-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanSeries_exact : atser q11EdgeS003G025082P02AtanRatio = q11EdgeS003G025082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P02AtanRatio q11EdgeS003G025082P02AtanDown q11EdgeS003G025082P02AtanUp q11EdgeS003G025082P02AtanH0 q11EdgeS003G025082P02AtanP6 q11EdgeS003G025082P02AtanSeries
    q11EdgeS003G025082P02AtanDown_exact q11EdgeS003G025082P02AtanUp_exact q11EdgeS003G025082P02AtanH0_exact q11EdgeS003G025082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P02AtanDown = N3.frac (-61786183575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082P02AtanUp = N3.frac (-30893091787) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082P02AtanH0 = N3.frac (198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_101896377c3b42b0
  have hBridge7 : q11EdgeS003G025082P02AtanP6 = N3.frac (3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c62027cf642ff03b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-61786183575 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61786183574 rfl
  have hBridge11 : q11EdgeS003G025082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-61786183575 : Int) * (198624345128323626449372463884973708365326031286019047177400449365714027987088498897556880089138215376695152646736046245577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (-12272240250562760515810652497147043229108547333764166179849449755797499244162937722655634512191756138812374478243880477898910053797775 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanH0) = N3.frac (-12272240250562760515810652497147043229108547333764166179849449755797499244162937722655634512191756138812374478243880477898910053797775) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G025082P02AtanDown) = N3.frac (61786183575) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-61786183575) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (61786183575 : Int) * (3095255080739411525450977826739940550211394520163003832624382122762752209800268909760076231452337400668197424984037876129150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (191243998630016727248984900666208510619947726879540393725958647857967594206956328942801179242508307500523573764406055659268796443939208984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G025082P02AtanDown) * q11EdgeS003G025082P02AtanP6) = N3.frac (191243998630016727248984900666208510619947726879540393725958647857967594206956328942801179242508307500523573764406055659268796443939208984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (191243998630016727248984900666208510619947726879540393725958647857967594206956328942801179242508307500523573764406055659268796443939208984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (191243998630016727248984900666208510619947726879540393725958647857967594206956328942801179242508307500523573764406055659268796443939208984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G025082P02AtanDown) * q11EdgeS003G025082P02AtanP6) / (13 : Rat)) = N3.frac (191243998630016727248984900666208510619947726879540393725958647857967594206956328942801179242508307500523573764406055659268796443939208984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-12272240250562760515810652497147043229108547333764166179849449755797499244162937722655634512191756138812374478243880477898910053797775 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (191243998630016727248984900666208510619947726879540393725958647857967594206956328942801179242508307500523573764406055659268796443939208984375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanH0) - (((-q11EdgeS003G025082P02AtanDown) * q11EdgeS003G025082P02AtanP6) / (13 : Rat))) = N3.frac (-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-12272240250562760515810652497147043229108547333764166179849449755797499244162937722655634512191756138812374478243880477898910053797775 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (191243998630016727248984900666208510619947726879540393725958647857967594206956328942801179242508307500523573764406055659268796443939208984375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-192870965344449941012407380044465501329045728997338789482625076525380631467666288993914289845130412648224461584013834455059385855709311334536014143382026462325 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanH0) + (((-q11EdgeS003G025082P02AtanDown) * q11EdgeS003G025082P02AtanP6) / (13 : Rat))) = N3.frac (-192870965344449941012407380044465501329045728997338789482625076525380631467666288993914289845130412648224461584013834455059385855709311334536014143382026462325) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-30893091787 : Int) * 1099511627776 - (-61786183575 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G025082P02AtanUp - q11EdgeS003G025082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-192870965344449941012407380044465501329045728997338789482625076525380631467666288993914289845130412648224461584013834455059385855709311334536014143382026462325 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanH0) + (((-q11EdgeS003G025082P02AtanDown) * q11EdgeS003G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P02AtanUp - q11EdgeS003G025082P02AtanDown)) = N3.frac (-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G025082P02AtanSeries.lo = N3.frac (-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70da1ce8352dcbba
  have hBridge53 : q11EdgeS003G025082P02AtanSeries.hi = N3.frac (-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb82e488a32df57
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanH0) - (((-q11EdgeS003G025082P02AtanDown) * q11EdgeS003G025082P02AtanP6) / (13 : Rat))) = q11EdgeS003G025082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G025082P02AtanDown * q11EdgeS003G025082P02AtanH0) + (((-q11EdgeS003G025082P02AtanDown) * q11EdgeS003G025082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P02AtanUp - q11EdgeS003G025082P02AtanDown)) = q11EdgeS003G025082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3da5d406807069fe : q11EdgeS003G025082P02AtanShifted.lo = N3.frac (309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73593ef4ea28004d : q11EdgeS003G025082P02AtanShifted.hi = N3.frac (309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanShifted_exact : atanS q11EdgeS003G025082P02AtanReduced = q11EdgeS003G025082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P02AtanReduced q11EdgeS003G025082P02AtanRatio q11EdgeS003G025082P02AtanIndex q11EdgeS003G025082P02AtanSeries q11EdgeS003G025082P02AtanShifted
    q11EdgeS003G025082P02AtanIndex_exact q11EdgeS003G025082P02AtanRatio_exact q11EdgeS003G025082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P02AtanSeries.lo = N3.frac (-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70da1ce8352dcbba
  have hBridge9 : q11EdgeS003G025082P02AtanSeries.hi = N3.frac (-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb82e488a32df57
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-192870965344449970463983169067041497672720431593449424954575015974601265265298059120923797716405069839606064930293189535689745574241882861930666510020210056075 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P02AtanSeries.lo) = N3.frac (309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (-192870965341325070713541071820852522502022769525284442741817440403370615351081291883355704459389986239057906120882847697006857826190967910881046569790429996149 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P02AtanSeries.hi) = N3.frac (309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P02AtanShifted.lo = N3.frac (309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3da5d406807069fe
  have hBridge21 : q11EdgeS003G025082P02AtanShifted.hi = N3.frac (309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73593ef4ea28004d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P02AtanSeries.lo) = q11EdgeS003G025082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P02AtanSeries.hi) = q11EdgeS003G025082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fa4d95f397ca338b : q11EdgeS003G025082P02AtanPositive.lo = N3.frac (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25e8810e063215c3 : q11EdgeS003G025082P02AtanPositive.hi = N3.frac (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P02AtanPositive_exact : atanP q11EdgeS003G025082P02AtanMagnitude = q11EdgeS003G025082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P02AtanMagnitude q11EdgeS003G025082P02AtanReduced q11EdgeS003G025082P02AtanShifted q11EdgeS003G025082P02AtanPositive
    q11EdgeS003G025082P02AtanReduced_exact q11EdgeS003G025082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P02AtanMagnitude = N3.frac (9451093002979059873461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (9451093002979059873461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7644792333329059873460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P02AtanShifted.lo = N3.frac (309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3da5d406807069fe
  have hBridge24 : q11EdgeS003G025082P02AtanShifted.hi = N3.frac (309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73593ef4ea28004d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (309388339921471357959317757707783706553760306518367242696904206356492191410481630752205824018091652486461884101678486834662830989101936039402923132624900328885313021432174087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P02AtanShifted.hi) = N3.frac (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (309388339919981289639370629553038740287416929992466660944487461978080851350714563243406832822605518286974750594087020957027275075294168509941644670111216809339573560334739961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P02AtanShifted.lo) = N3.frac (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P02AtanPositive.lo = N3.frac (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa4d95f397ca338b
  have hBridge46 : q11EdgeS003G025082P02AtanPositive.hi = N3.frac (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25e8810e063215c3
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P02AtanShifted.hi) = q11EdgeS003G025082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P02AtanShifted.lo) = q11EdgeS003G025082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P02AtanValue_exact : atanI q11EdgeS003G025082P02AtanArgument = q11EdgeS003G025082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P02AtanArgument q11EdgeS003G025082P02AtanMagnitude q11EdgeS003G025082P02AtanPositive q11EdgeS003G025082P02AtanValue
    q11EdgeS003G025082P02AtanMagnitude_exact q11EdgeS003G025082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P02AtanArgument = N3.frac (9451093002979059873461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (9451093002979059873461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9451093002979059873461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P02AtanPositive.lo = N3.frac (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa4d95f397ca338b
  have hBridge10 : q11EdgeS003G025082P02AtanPositive.hi = N3.frac (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25e8810e063215c3
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1519473208125 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 69577854345157209556337122829596455510133419951639580436704841264422372826679938995204566427323060389817960338220929580055412920329124002495763415491972630328577462766665728 rfl
  have hInt13 : (2264097546574139412037678756499482788660621117251846819290627163273798603498929663982083725726340275456502207675860745877584859617534963450275273753887871242613011393250716153 : Int) * 1099511627776 < ((1519473208125 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1568754144906861796385264320432616920174295924092914346699682488467692592273859675723872114781791970264200825067622885960057823980886515220695164642990715369671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P02AtanPositive.lo) = N3.frac (1519473208125) 1099511627776 := root129_rdn_cert (1519473208125 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1519473208127 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 69593308062480067970331915603496259562056224309316517566304433011985588092699172916098238912608350615913771271549294013692638726344752102835186583845038979257458715938258943 rfl
  have hInt17 : (2264097546575629480365817544650487849956672500994058467921466054372432713194378668139543291747329107729584724589497786908490509458371950057437118400907632958274705494640563719 : Int) * 1099511627776 ≤ (1519473208127 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1568738691189538937971269527658717116122373119735237409570082896720129377007840441802978442296506680038105014134294521526420598174870887120355741474637649020742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G025082P02AtanPositive.hi) = N3.frac (1519473208127) 1099511627776 := root129_rup_cert (1519473208127 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P02AtanValue.lo = N3.frac (1519473208125) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G025082P02AtanValue.hi = N3.frac (1519473208127) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1519473208125 : Int) * 1099511627776 = (1519473208125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P02AtanPositive.lo) = q11EdgeS003G025082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1519473208127 : Int) * 1099511627776 = (1519473208127 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P02AtanPositive.hi) = q11EdgeS003G025082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P02 : EV := ⟨⟨((-214611064049 : Rat) / 1099511627776), ((-107305532023 : Rat) / 549755813888)⟩, ⟨((1385490744783 : Rat) / 2199023255552), ((1385490744785 : Rat) / 2199023255552)⟩, ⟨((1519473208125 : Rat) / 1099511627776), ((1519473208127 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G025082P02AtU_exact : edge q11EdgeS003G025082P02U q11EdgeS003G025082Y = q11EdgeS003G025082P02 := by
  refine q11Edge082_exact q11EdgeS003G025082P02U q11EdgeS003G025082Y q11EdgeS003G025082P02LogArgument q11EdgeS003G025082P02AtanArgument q11EdgeS003G025082P02LogValue q11EdgeS003G025082P02AtanValue q11EdgeS003G025082P02
    q11EdgeS003G025082P02LogArgument_exact q11EdgeS003G025082P02AtanArgument_exact q11EdgeS003G025082P02LogValue_exact q11EdgeS003G025082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P02U = N3.frac (9451093002979059873461) (5124434015719686445000) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (5124434015719686445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5124434015719686444999 rfl
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (9451093002979059873461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9451093002979059873461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P02LogValue.lo = N3.frac (1385490744783) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082P02LogValue.hi = N3.frac (1385490744785) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1385490744783 : Int) * (2199023255552 : Int) = (1385490744783 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.lo) = N3.frac (1385490744783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1385490744785 : Int) * (2199023255552 : Int) = (1385490744785 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.hi) = N3.frac (1385490744785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P02AtanValue.lo = N3.frac (1519473208125) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G025082P02AtanValue.hi = N3.frac (1519473208127) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1385490744783 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-813532510769 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.lo) - (1 : Rat)) = N3.frac (-813532510769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9451093002979059873461 : Int) * (-813532510769 : Int) * (11268749572109313630540545392640000 : Int) = (-7688771420224882575587906759801509 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.lo) - (1 : Rat))) = N3.frac (-7688771420224882575587906759801509) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (1519473208125 : Int) * (8803710603210401273859801088 : Int) = (4288477302111595813916015625 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P02AtanValue.lo) = N3.frac (4288477302111595813916015625) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7688771420224882575587906759801509 : Int) * 8803710603210401273859801088 + (4288477302111595813916015625 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-2199520473522039933775406759801509 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge57 : ((q11EdgeS003G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P02AtanValue.lo)) = N3.frac (-2199520473522039933775406759801509) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1385490744785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-813532510767 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.hi) - (1 : Rat)) = N3.frac (-813532510767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9451093002979059873461 : Int) * (-813532510767 : Int) * (11268749572109313630540545392640000 : Int) = (-7688771420205980389581948640054587 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7688771420205980389581948640054587) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (1519473208127 : Int) * (8803710603210401273859801088 : Int) = (4288477302117240503508671875 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P02AtanValue.hi) = N3.frac (4288477302117240503508671875) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7688771420205980389581948640054587 : Int) * 8803710603210401273859801088 + (4288477302117240503508671875 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-2199520473495912545090848640054587 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge77 : ((q11EdgeS003G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P02AtanValue.hi)) = N3.frac (-2199520473495912545090848640054587) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-214611064049 : Int) * 11268749572109313630540545392640000 ≤ (-2199520473522039933775406759801509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3236816195892982085383889948246016 rfl
  have hInt80 : (-2199520473522039933775406759801509 : Int) * 1099511627776 < ((-214611064049 : Int)+1) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8031933376216331545156655444393983 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P02AtanValue.lo))) = N3.frac (-214611064049) 1099511627776 := root129_rdn_cert (-214611064049 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-214611064046 : Int)-1) * 11268749572109313630540545392640000 < (-2199520473495912545090848640054587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9426684713769096462518936548671487 rfl
  have hInt84 : (-2199520473495912545090848640054587 : Int) * 1099511627776 ≤ (-214611064046 : Int) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1842064858340217168021608843968512 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P02AtanValue.hi))) = N3.frac (-214611064046) 1099511627776 := root129_rup_cert (-214611064046 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P02.g.lo = N3.frac (-214611064049) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-214611064049 : Int) * 1099511627776 = (-214611064049 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P02AtanValue.lo))) = q11EdgeS003G025082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P02.g.hi = N3.frac (-107305532023) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-214611064046 : Int) * 549755813888 = (-107305532023 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P02AtanValue.hi))) = q11EdgeS003G025082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P02.l.lo = N3.frac (1385490744783) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1385490744783 : Int) * 2199023255552 = (1385490744783 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.lo) = q11EdgeS003G025082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P02.l.hi = N3.frac (1385490744785) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1385490744785 : Int) * 2199023255552 = (1385490744785 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P02LogValue.hi) = q11EdgeS003G025082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P02.a.lo = N3.frac (1519473208125) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1519473208125 : Int) * 1099511627776 = (1519473208125 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G025082P02AtanValue.lo = q11EdgeS003G025082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P02.a.hi = N3.frac (1519473208127) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1519473208127 : Int) * 1099511627776 = (1519473208127 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G025082P02AtanValue.hi = q11EdgeS003G025082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P02_exact : edge (q11EdgeS003G025082X - pinnedEdge 2) q11EdgeS003G025082Y = q11EdgeS003G025082P02 := by
  rw [q11EdgeS003G025082P02U_exact]
  exact q11EdgeS003G025082P02AtU_exact

end Li2Lean.P0.Q11Data
end
