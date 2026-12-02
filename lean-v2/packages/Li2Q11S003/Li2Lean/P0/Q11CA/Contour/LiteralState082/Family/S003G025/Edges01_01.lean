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
def q11EdgeS003G025082P01U : Rat := ((5045823627472010339543 : Rat) / 2562217007859843222500)
def q11EdgeS003G025082P01LogArgument : Rat := ((26276016606849306583912142325557498149448849 : Rat) / 6564955995366247905825700482279184506250000)
def q11EdgeS003G025082P01AtanArgument : Rat := ((5045823627472010339543 : Rat) / 903150334825000000000)
theorem q11EdgeS003G025082P01U_exact : q11EdgeS003G025082X - pinnedEdge 1 = q11EdgeS003G025082P01U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (12 : Int) * 5124434015719686445000) * (2562217007859843222500 : Int) = (5045823627472010339543 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 1) = N3.frac (5045823627472010339543) (2562217007859843222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P01U = N3.frac (5045823627472010339543) (2562217007859843222500) := rfl
  have hInt9 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5045823627472010339543 : Int) * 2562217007859843222500 = (5045823627472010339543 : Int) * 2562217007859843222500 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 1) = q11EdgeS003G025082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P01LogArgument_exact : q11EdgeS003G025082P01U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P01LogArgument := by
  have hBridge1 : q11EdgeS003G025082P01U = N3.frac (5045823627472010339543) (2562217007859843222500) := rfl
  have hInt2 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5045823627472010339543 : Int) * (5045823627472010339543 : Int) * (6564955995366247905825700482279184506250000 : Int) = (25460336079554796976131517325557498149448849 : Int) * 2562217007859843222500 * 2562217007859843222500 := rfl
  have hBridge6 : (q11EdgeS003G025082P01U * q11EdgeS003G025082P01U) = N3.frac (25460336079554796976131517325557498149448849) (6564955995366247905825700482279184506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01U ^ 2) = (q11EdgeS003G025082P01U * q11EdgeS003G025082P01U) := pow_two q11EdgeS003G025082P01U
  have hBridge8 : (q11EdgeS003G025082P01U ^ 2) = N3.frac (25460336079554796976131517325557498149448849) (6564955995366247905825700482279184506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25460336079554796976131517325557498149448849 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 6564955995366247905825700482279184506250000) * (6564955995366247905825700482279184506250000 : Int) = (26276016606849306583912142325557498149448849 : Int) * 6564955995366247905825700482279184506250000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P01U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (26276016606849306583912142325557498149448849) (6564955995366247905825700482279184506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P01LogArgument = N3.frac (26276016606849306583912142325557498149448849) (6564955995366247905825700482279184506250000) := rfl
  have hInt23 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26276016606849306583912142325557498149448849 : Int) * 6564955995366247905825700482279184506250000 = (26276016606849306583912142325557498149448849 : Int) * 6564955995366247905825700482279184506250000 := rfl
  have hBridge26 : ((q11EdgeS003G025082P01U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P01AtanArgument_exact : q11EdgeS003G025082P01U / q11EdgeS003G025082Y = q11EdgeS003G025082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P01U = N3.frac (5045823627472010339543) (2562217007859843222500) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5045823627472010339543 : Int) * 1024886803143937289 * (903150334825000000000 : Int) = (5045823627472010339543 : Int) * 2562217007859843222500 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P01U / q11EdgeS003G025082Y) = N3.frac (5045823627472010339543) (903150334825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P01AtanArgument = N3.frac (5045823627472010339543) (903150334825000000000) := rfl
  have hInt10 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5045823627472010339543 : Int) * 903150334825000000000 = (5045823627472010339543 : Int) * 903150334825000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P01U / q11EdgeS003G025082Y) = q11EdgeS003G025082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P01LogK : Int := 2
def q11EdgeS003G025082P01LogDown : Rat := ((275047405223 : Rat) / 274877906944)
def q11EdgeS003G025082P01LogUp : Rat := ((1100189620893 : Rat) / 1099511627776)
def q11EdgeS003G025082P01LogY : Rat := ((169498279 : Rat) / 549925312167)
theorem q11EdgeS003G025082P01LogK_exact : logRed q11EdgeS003G025082P01LogArgument = q11EdgeS003G025082P01LogK := by
  have hBridge1 : q11EdgeS003G025082P01LogArgument = N3.frac (26276016606849306583912142325557498149448849) (6564955995366247905825700482279184506250000) := rfl
  have hInt2 : (6564955995366247905825700482279184506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1017081107083438111797096385535180976146351 : Int) * 26276016606849306583912142325557498149448849 + (4070833083892767759798319790031896983725698 : Int) * 6564955995366247905825700482279184506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P01LogArgument.num = (26276016606849306583912142325557498149448849 : Int) ∧ q11EdgeS003G025082P01LogArgument.den = (6564955995366247905825700482279184506250000 : Nat) := N3.canonical hInt2 (-1017081107083438111797096385535180976146351) (4070833083892767759798319790031896983725698) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26276016606849306583912142325557498149448849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26276016606849306583912142325557498149448849 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26276016606849306583912142325557498149448849 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6564955995366247905825700482279184506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6564955995366247905825700482279184506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6564955995366247905825700482279184506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26276016606849306583912142325557498149448849 : Int) * 1 * (26259823981464991623302801929116738025000000 : Int) = (26276016606849306583912142325557498149448849 : Int) * 6564955995366247905825700482279184506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P01LogArgument / pow2z (2 : Int)) = N3.frac (26276016606849306583912142325557498149448849) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26276016606849306583912142325557498149448849 : Int) * 3 ≤ (4 : Int) * 26259823981464991623302801929116738025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26211246105312046741474780739794457651653453 rfl
  have hBridge42 : (q11EdgeS003G025082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt45 : (2 : Int) * 26259823981464991623302801929116738025000000 ≤ (26276016606849306583912142325557498149448849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26308401857617936505130823118439018398346547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26276016606849306583912142325557498149448849 : Int) - (Nat.log2 6564955995366247905825700482279184506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G025082P01LogDown_exact : rdn (q11EdgeS003G025082P01LogArgument / pow2z q11EdgeS003G025082P01LogK) = q11EdgeS003G025082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogArgument = N3.frac (26276016606849306583912142325557498149448849) (6564955995366247905825700482279184506250000) := rfl
  have hInt10 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26276016606849306583912142325557498149448849 : Int) * 1 * (26259823981464991623302801929116738025000000 : Int) = (26276016606849306583912142325557498149448849 : Int) * 6564955995366247905825700482279184506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P01LogArgument / pow2z q11EdgeS003G025082P01LogK) = N3.frac (26276016606849306583912142325557498149448849) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26259823981464991623302801929116738025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1100189620892 : Int) * 26259823981464991623302801929116738025000000 ≤ (26276016606849306583912142325557498149448849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7470144002648215228800652846180862939629824 rfl
  have hInt18 : (26276016606849306583912142325557498149448849 : Int) * 1099511627776 < ((1100189620892 : Int)+1) * 26259823981464991623302801929116738025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18789679978816776394502149082935875085370175 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P01LogArgument / pow2z q11EdgeS003G025082P01LogK)) = N3.frac (1100189620892) 1099511627776 := root129_rdn_cert (1100189620892 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P01LogDown = N3.frac (275047405223) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1100189620892 : Int) * 274877906944 = (275047405223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P01LogArgument / pow2z q11EdgeS003G025082P01LogK)) = q11EdgeS003G025082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P01LogUp_exact : rup (q11EdgeS003G025082P01LogArgument / pow2z q11EdgeS003G025082P01LogK) = q11EdgeS003G025082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogArgument = N3.frac (26276016606849306583912142325557498149448849) (6564955995366247905825700482279184506250000) := rfl
  have hInt10 : (6564955995366247905825700482279184506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26276016606849306583912142325557498149448849 : Int) * 1 * (26259823981464991623302801929116738025000000 : Int) = (26276016606849306583912142325557498149448849 : Int) * 6564955995366247905825700482279184506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P01LogArgument / pow2z q11EdgeS003G025082P01LogK) = N3.frac (26276016606849306583912142325557498149448849) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26259823981464991623302801929116738025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1100189620893 : Int)-1) * 26259823981464991623302801929116738025000000 < (26276016606849306583912142325557498149448849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7470144002648215228800652846180862939629823 rfl
  have hInt18 : (26276016606849306583912142325557498149448849 : Int) * 1099511627776 ≤ (1100189620893 : Int) * 26259823981464991623302801929116738025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18789679978816776394502149082935875085370176 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P01LogArgument / pow2z q11EdgeS003G025082P01LogK)) = N3.frac (1100189620893) 1099511627776 := root129_rup_cert (1100189620893 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P01LogUp = N3.frac (1100189620893) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1100189620893 : Int) * 1099511627776 = (1100189620893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P01LogArgument / pow2z q11EdgeS003G025082P01LogK)) = q11EdgeS003G025082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P01LogY_exact : logCoordinate q11EdgeS003G025082P01LogDown = q11EdgeS003G025082P01LogY := by
  have hBridge1 : q11EdgeS003G025082P01LogDown = N3.frac (275047405223) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((275047405223 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (169498279 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P01LogDown - (1 : Rat)) = N3.frac (169498279) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((275047405223 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (549925312167 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P01LogDown + (1 : Rat)) = N3.frac (549925312167) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169498279 : Int) * 274877906944 * (549925312167 : Int) = (169498279 : Int) * 274877906944 * (549925312167 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P01LogDown - (1 : Rat)) / (q11EdgeS003G025082P01LogDown + (1 : Rat))) = N3.frac (169498279) (549925312167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P01LogDown = ((q11EdgeS003G025082P01LogDown - (1 : Rat)) / (q11EdgeS003G025082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P01LogDown = N3.frac (169498279) (549925312167) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt23 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169498279 : Int) * 549925312167 = (169498279 : Int) * 549925312167 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P01LogDown = q11EdgeS003G025082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P01LogH0 : Rat := ((139123278466511461088945583470057764990756802774347201435112519216616341621435693819344452838592963945212724564413241684 : Rat) / 139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695)
def q11EdgeS003G025082P01LogH1 : Rat := ((153345536612664846818728104244309166166737975196326545333495858034423338817349438739965633369629 : Rat) / 460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255)
def q11EdgeS003G025082P01LogH2 : Rat := ((304239062880524840797888137184926129075596743448834861334859826294669984 : Rat) / 1521195211178760255744439897343501040861820893245585709495647947534520295)
def q11EdgeS003G025082P01LogH3 : Rat := ((143717454773205179564151948552513524956985588785 : Rat) / 1006022109078649849397023895075969998432163823531)
def q11EdgeS003G025082P01LogH4 : Rat := ((369621844127632848472372 : Rat) / 3326596338581696380594779)
def q11EdgeS003G025082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P01LogP1 : Rat := ((28729666583961841 : Rat) / 302417848961972398235889)
def q11EdgeS003G025082P01LogP2 : Rat := ((825393742025613638361643744109281 : Rat) / 91456555370786349945183990461451818039287620321)
def q11EdgeS003G025082P01LogP3 : Rat := ((23713287008884492418331221391622815226334637946321 : Rat) / 27658094748704731922626179951700018924760379877192467445375417227900369)
def q11EdgeS003G025082P01LogP4 : Rat := ((681274829375045237627759816912620871062949709601935115988070336961 : Rat) / 8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041)
def q11EdgeS003G025082P01LogP5 : Rat := ((19572798699990542000748468291509844200384630132604328145569928260339073035235905201 : Rat) / 2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449)
def q11EdgeS003G025082P01LogP6 : Rat := ((562319980765730037209358833371567381029300784123039578116321007018633916197466161522209936477435041 : Rat) / 764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161)
theorem q11EdgeS003G025082P01LogH6_exact : hsum (q11EdgeS003G025082P01LogY ^ 2) 6 0 = q11EdgeS003G025082P01LogH6 := by
  have hBridge1 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt2 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge6 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge8 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P01LogH5_exact : hsum (q11EdgeS003G025082P01LogY ^ 2) 5 1 = q11EdgeS003G025082P01LogH5 := by
  have hBridge1 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt2 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge6 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge8 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28729666583961841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 302417848961972398235889 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH6)) = q11EdgeS003G025082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 5 0 q11EdgeS003G025082P01LogH6 q11EdgeS003G025082P01LogH5 q11EdgeS003G025082P01LogH6_exact hBridge32
theorem q11EdgeS003G025082P01LogH4_exact : hsum (q11EdgeS003G025082P01LogY ^ 2) 4 2 = q11EdgeS003G025082P01LogH4 := by
  have hBridge1 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt2 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge6 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge8 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogH4 = N3.frac (369621844127632848472372) (3326596338581696380594779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3326596338581696380594779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28729666583961841 : Int) * (1 : Int) * (3326596338581696380594779 : Int) = (28729666583961841 : Int) * 302417848961972398235889 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH5) = N3.frac (28729666583961841) (3326596338581696380594779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3326596338581696380594779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3326596338581696380594779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3326596338581696380594779 + (28729666583961841 : Int) * 9) * (3326596338581696380594779 : Int) = (369621844127632848472372 : Int) * 9 * 3326596338581696380594779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH5)) = N3.frac (369621844127632848472372) (3326596338581696380594779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3326596338581696380594779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3326596338581696380594779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (369621844127632848472372 : Int) * 3326596338581696380594779 = (369621844127632848472372 : Int) * 3326596338581696380594779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH5)) = q11EdgeS003G025082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 4 1 q11EdgeS003G025082P01LogH5 q11EdgeS003G025082P01LogH4 q11EdgeS003G025082P01LogH5_exact hBridge32
theorem q11EdgeS003G025082P01LogH3_exact : hsum (q11EdgeS003G025082P01LogY ^ 2) 3 3 = q11EdgeS003G025082P01LogH3 := by
  have hBridge1 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt2 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge6 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge8 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogH3 = N3.frac (143717454773205179564151948552513524956985588785) (1006022109078649849397023895075969998432163823531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P01LogH4 = N3.frac (369621844127632848472372) (3326596338581696380594779) := rfl
  have hInt19 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3326596338581696380594779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1006022109078649849397023895075969998432163823531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28729666583961841 : Int) * (369621844127632848472372 : Int) * (1006022109078649849397023895075969998432163823531 : Int) = (10619112343936005677827374953752390756852 : Int) * 302417848961972398235889 * 3326596338581696380594779 := rfl
  have hBridge23 : ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH4) = N3.frac (10619112343936005677827374953752390756852) (1006022109078649849397023895075969998432163823531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1006022109078649849397023895075969998432163823531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1006022109078649849397023895075969998432163823531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1006022109078649849397023895075969998432163823531 + (10619112343936005677827374953752390756852 : Int) * 7) * (1006022109078649849397023895075969998432163823531 : Int) = (143717454773205179564151948552513524956985588785 : Int) * 7 * 1006022109078649849397023895075969998432163823531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH4)) = N3.frac (143717454773205179564151948552513524956985588785) (1006022109078649849397023895075969998432163823531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1006022109078649849397023895075969998432163823531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1006022109078649849397023895075969998432163823531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143717454773205179564151948552513524956985588785 : Int) * 1006022109078649849397023895075969998432163823531 = (143717454773205179564151948552513524956985588785 : Int) * 1006022109078649849397023895075969998432163823531 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH4)) = q11EdgeS003G025082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 3 2 q11EdgeS003G025082P01LogH4 q11EdgeS003G025082P01LogH3 q11EdgeS003G025082P01LogH4_exact hBridge32
theorem q11EdgeS003G025082P01LogH2_exact : hsum (q11EdgeS003G025082P01LogY ^ 2) 2 4 = q11EdgeS003G025082P01LogH2 := by
  have hBridge1 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt2 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge6 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge8 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogH2 = N3.frac (304239062880524840797888137184926129075596743448834861334859826294669984) (1521195211178760255744439897343501040861820893245585709495647947534520295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P01LogH3 = N3.frac (143717454773205179564151948552513524956985588785) (1006022109078649849397023895075969998432163823531) := rfl
  have hInt19 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1006022109078649849397023895075969998432163823531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304239042235752051148887979468700208172364178649117141899129589506904059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28729666583961841 : Int) * (143717454773205179564151948552513524956985588785 : Int) * (304239042235752051148887979468700208172364178649117141899129589506904059 : Int) = (4128954557929800031543245184180646512959943543887146047357553185 : Int) * 302417848961972398235889 * 1006022109078649849397023895075969998432163823531 := rfl
  have hBridge23 : ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH3) = N3.frac (4128954557929800031543245184180646512959943543887146047357553185) (304239042235752051148887979468700208172364178649117141899129589506904059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304239042235752051148887979468700208172364178649117141899129589506904059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1521195211178760255744439897343501040861820893245585709495647947534520295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304239042235752051148887979468700208172364178649117141899129589506904059 + (4128954557929800031543245184180646512959943543887146047357553185 : Int) * 5) * (1521195211178760255744439897343501040861820893245585709495647947534520295 : Int) = (304239062880524840797888137184926129075596743448834861334859826294669984 : Int) * 5 * 304239042235752051148887979468700208172364178649117141899129589506904059 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH3)) = N3.frac (304239062880524840797888137184926129075596743448834861334859826294669984) (1521195211178760255744439897343501040861820893245585709495647947534520295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1521195211178760255744439897343501040861820893245585709495647947534520295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1521195211178760255744439897343501040861820893245585709495647947534520295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304239062880524840797888137184926129075596743448834861334859826294669984 : Int) * 1521195211178760255744439897343501040861820893245585709495647947534520295 = (304239062880524840797888137184926129075596743448834861334859826294669984 : Int) * 1521195211178760255744439897343501040861820893245585709495647947534520295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH3)) = q11EdgeS003G025082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 2 3 q11EdgeS003G025082P01LogH3 q11EdgeS003G025082P01LogH2 q11EdgeS003G025082P01LogH3_exact hBridge32
theorem q11EdgeS003G025082P01LogH1_exact : hsum (q11EdgeS003G025082P01LogY ^ 2) 1 5 = q11EdgeS003G025082P01LogH1 := by
  have hBridge1 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt2 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge6 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge8 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogH1 = N3.frac (153345536612664846818728104244309166166737975196326545333495858034423338817349438739965633369629) (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P01LogH2 = N3.frac (304239062880524840797888137184926129075596743448834861334859826294669984) (1521195211178760255744439897343501040861820893245585709495647947534520295) := rfl
  have hInt19 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1521195211178760255744439897343501040861820893245585709495647947534520295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28729666583961841 : Int) * (304239062880524840797888137184926129075596743448834861334859826294669984 : Int) * (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 : Int) = (8740686838374479844652548765251773425584802973961816133293131896348347860521036344080544 : Int) * 302417848961972398235889 * 1521195211178760255744439897343501040861820893245585709495647947534520295 := rfl
  have hBridge23 : ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH2) = N3.frac (8740686838374479844652548765251773425584802973961816133293131896348347860521036344080544) (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 + (8740686838374479844652548765251773425584802973961816133293131896348347860521036344080544 : Int) * 3) * (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 : Int) = (153345536612664846818728104244309166166737975196326545333495858034423338817349438739965633369629 : Int) * 3 * 460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH2)) = N3.frac (153345536612664846818728104244309166166737975196326545333495858034423338817349438739965633369629) (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153345536612664846818728104244309166166737975196326545333495858034423338817349438739965633369629 : Int) * 460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 = (153345536612664846818728104244309166166737975196326545333495858034423338817349438739965633369629 : Int) * 460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH2)) = q11EdgeS003G025082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 1 4 q11EdgeS003G025082P01LogH2 q11EdgeS003G025082P01LogH1 q11EdgeS003G025082P01LogH2_exact hBridge32
theorem q11EdgeS003G025082P01LogH0_exact : hsum (q11EdgeS003G025082P01LogY ^ 2) 0 6 = q11EdgeS003G025082P01LogH0 := by
  have hBridge1 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt2 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge6 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge8 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P01LogH0 = N3.frac (139123278466511461088945583470057764990756802774347201435112519216616341621435693819344452838592963945212724564413241684) (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P01LogH1 = N3.frac (153345536612664846818728104244309166166737975196326545333495858034423338817349438739965633369629) (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255) := rfl
  have hInt19 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (28729666583961841 : Int) * (153345536612664846818728104244309166166737975196326545333495858034423338817349438739965633369629 : Int) * (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 : Int) = (4405566139020574288507888843999641777655576784809967034624380463830599250483778689432814485094947253173584326989 : Int) * 302417848961972398235889 * 460036583615934025332744778775281202744893648834570714115039174223874327407004734656787867867255 := rfl
  have hBridge23 : ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH1) = N3.frac (4405566139020574288507888843999641777655576784809967034624380463830599250483778689432814485094947253173584326989) (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 + (4405566139020574288507888843999641777655576784809967034624380463830599250483778689432814485094947253173584326989 : Int) * 1) * (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 : Int) = (139123278466511461088945583470057764990756802774347201435112519216616341621435693819344452838592963945212724564413241684 : Int) * 1 * 139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH1)) = N3.frac (139123278466511461088945583470057764990756802774347201435112519216616341621435693819344452838592963945212724564413241684) (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139123278466511461088945583470057764990756802774347201435112519216616341621435693819344452838592963945212724564413241684 : Int) * 139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 = (139123278466511461088945583470057764990756802774347201435112519216616341621435693819344452838592963945212724564413241684 : Int) * 139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P01LogY ^ 2) * q11EdgeS003G025082P01LogH1)) = q11EdgeS003G025082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 0 5 q11EdgeS003G025082P01LogH1 q11EdgeS003G025082P01LogH0 q11EdgeS003G025082P01LogH1_exact hBridge32
theorem q11EdgeS003G025082P01LogP0_exact : (q11EdgeS003G025082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P01LogP0 := by
  have hBridge1 : q11EdgeS003G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P01LogP1_exact : (q11EdgeS003G025082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P01LogP1 := by
  have hBridge1 : q11EdgeS003G025082P01LogP1 = N3.frac (28729666583961841) (302417848961972398235889) := rfl
  have hBridge2 : q11EdgeS003G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt4 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge8 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge10 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (28729666583961841 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 1 * 302417848961972398235889 := rfl
  have hBridge15 : (q11EdgeS003G025082P01LogP0 * (q11EdgeS003G025082P01LogY ^ 2)) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28729666583961841 : Int) * 302417848961972398235889 = (28729666583961841 : Int) * 302417848961972398235889 := rfl
  have hBridge19 : (q11EdgeS003G025082P01LogP0 * (q11EdgeS003G025082P01LogY ^ 2)) = q11EdgeS003G025082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 0 q11EdgeS003G025082P01LogP0 q11EdgeS003G025082P01LogP1 q11EdgeS003G025082P01LogP0_exact hBridge19
theorem q11EdgeS003G025082P01LogP2_exact : (q11EdgeS003G025082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P01LogP2 := by
  have hBridge1 : q11EdgeS003G025082P01LogP2 = N3.frac (825393742025613638361643744109281) (91456555370786349945183990461451818039287620321) := rfl
  have hBridge2 : q11EdgeS003G025082P01LogP1 = N3.frac (28729666583961841) (302417848961972398235889) := rfl
  have hBridge3 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt4 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge8 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge10 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge9.trans hBridge8
  have hInt11 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (91456555370786349945183990461451818039287620321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28729666583961841 : Int) * (28729666583961841 : Int) * (91456555370786349945183990461451818039287620321 : Int) = (825393742025613638361643744109281 : Int) * 302417848961972398235889 * 302417848961972398235889 := rfl
  have hBridge15 : (q11EdgeS003G025082P01LogP1 * (q11EdgeS003G025082P01LogY ^ 2)) = N3.frac (825393742025613638361643744109281) (91456555370786349945183990461451818039287620321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91456555370786349945183990461451818039287620321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (91456555370786349945183990461451818039287620321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825393742025613638361643744109281 : Int) * 91456555370786349945183990461451818039287620321 = (825393742025613638361643744109281 : Int) * 91456555370786349945183990461451818039287620321 := rfl
  have hBridge19 : (q11EdgeS003G025082P01LogP1 * (q11EdgeS003G025082P01LogY ^ 2)) = q11EdgeS003G025082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 1 q11EdgeS003G025082P01LogP1 q11EdgeS003G025082P01LogP2 q11EdgeS003G025082P01LogP1_exact hBridge19
theorem q11EdgeS003G025082P01LogP3_exact : (q11EdgeS003G025082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P01LogP3 := by
  have hBridge1 : q11EdgeS003G025082P01LogP3 = N3.frac (23713287008884492418331221391622815226334637946321) (27658094748704731922626179951700018924760379877192467445375417227900369) := rfl
  have hBridge2 : q11EdgeS003G025082P01LogP2 = N3.frac (825393742025613638361643744109281) (91456555370786349945183990461451818039287620321) := rfl
  have hBridge3 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt4 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge8 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge10 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge9.trans hBridge8
  have hInt11 : (91456555370786349945183990461451818039287620321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27658094748704731922626179951700018924760379877192467445375417227900369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825393742025613638361643744109281 : Int) * (28729666583961841 : Int) * (27658094748704731922626179951700018924760379877192467445375417227900369 : Int) = (23713287008884492418331221391622815226334637946321 : Int) * 91456555370786349945183990461451818039287620321 * 302417848961972398235889 := rfl
  have hBridge15 : (q11EdgeS003G025082P01LogP2 * (q11EdgeS003G025082P01LogY ^ 2)) = N3.frac (23713287008884492418331221391622815226334637946321) (27658094748704731922626179951700018924760379877192467445375417227900369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27658094748704731922626179951700018924760379877192467445375417227900369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27658094748704731922626179951700018924760379877192467445375417227900369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23713287008884492418331221391622815226334637946321 : Int) * 27658094748704731922626179951700018924760379877192467445375417227900369 = (23713287008884492418331221391622815226334637946321 : Int) * 27658094748704731922626179951700018924760379877192467445375417227900369 := rfl
  have hBridge19 : (q11EdgeS003G025082P01LogP2 * (q11EdgeS003G025082P01LogY ^ 2)) = q11EdgeS003G025082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 2 q11EdgeS003G025082P01LogP2 q11EdgeS003G025082P01LogP3 q11EdgeS003G025082P01LogP2_exact hBridge19
theorem q11EdgeS003G025082P01LogP4_exact : (q11EdgeS003G025082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P01LogP4 := by
  have hBridge1 : q11EdgeS003G025082P01LogP4 = N3.frac (681274829375045237627759816912620871062949709601935115988070336961) (8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041) := rfl
  have hBridge2 : q11EdgeS003G025082P01LogP3 = N3.frac (23713287008884492418331221391622815226334637946321) (27658094748704731922626179951700018924760379877192467445375417227900369) := rfl
  have hBridge3 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt4 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge8 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge10 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge9.trans hBridge8
  have hInt11 : (27658094748704731922626179951700018924760379877192467445375417227900369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23713287008884492418331221391622815226334637946321 : Int) * (28729666583961841 : Int) * (8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041 : Int) = (681274829375045237627759816912620871062949709601935115988070336961 : Int) * 27658094748704731922626179951700018924760379877192467445375417227900369 * 302417848961972398235889 := rfl
  have hBridge15 : (q11EdgeS003G025082P01LogP3 * (q11EdgeS003G025082P01LogY ^ 2)) = N3.frac (681274829375045237627759816912620871062949709601935115988070336961) (8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (681274829375045237627759816912620871062949709601935115988070336961 : Int) * 8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041 = (681274829375045237627759816912620871062949709601935115988070336961 : Int) * 8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041 := rfl
  have hBridge19 : (q11EdgeS003G025082P01LogP3 * (q11EdgeS003G025082P01LogY ^ 2)) = q11EdgeS003G025082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 3 q11EdgeS003G025082P01LogP3 q11EdgeS003G025082P01LogP4 q11EdgeS003G025082P01LogP3_exact hBridge19
theorem q11EdgeS003G025082P01LogP5_exact : (q11EdgeS003G025082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P01LogP5 := by
  have hBridge1 : q11EdgeS003G025082P01LogP5 = N3.frac (19572798699990542000748468291509844200384630132604328145569928260339073035235905201) (2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449) := rfl
  have hBridge2 : q11EdgeS003G025082P01LogP4 = N3.frac (681274829375045237627759816912620871062949709601935115988070336961) (8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041) := rfl
  have hBridge3 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt4 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge8 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge10 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge9.trans hBridge8
  have hInt11 : (8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (681274829375045237627759816912620871062949709601935115988070336961 : Int) * (28729666583961841 : Int) * (2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449 : Int) = (19572798699990542000748468291509844200384630132604328145569928260339073035235905201 : Int) * 8364301520289709551504450523186930958998066342446740256637075894979533225581904266487052143041 * 302417848961972398235889 := rfl
  have hBridge15 : (q11EdgeS003G025082P01LogP4 * (q11EdgeS003G025082P01LogY ^ 2)) = N3.frac (19572798699990542000748468291509844200384630132604328145569928260339073035235905201) (2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19572798699990542000748468291509844200384630132604328145569928260339073035235905201 : Int) * 2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449 = (19572798699990542000748468291509844200384630132604328145569928260339073035235905201 : Int) * 2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449 := rfl
  have hBridge19 : (q11EdgeS003G025082P01LogP4 * (q11EdgeS003G025082P01LogY ^ 2)) = q11EdgeS003G025082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 4 q11EdgeS003G025082P01LogP4 q11EdgeS003G025082P01LogP5 q11EdgeS003G025082P01LogP4_exact hBridge19
theorem q11EdgeS003G025082P01LogP6_exact : (q11EdgeS003G025082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P01LogP6 := by
  have hBridge1 : q11EdgeS003G025082P01LogP6 = N3.frac (562319980765730037209358833371567381029300784123039578116321007018633916197466161522209936477435041) (764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161) := rfl
  have hBridge2 : q11EdgeS003G025082P01LogP5 = N3.frac (19572798699990542000748468291509844200384630132604328145569928260339073035235905201) (2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449) := rfl
  have hBridge3 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hInt4 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge8 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge10 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge9.trans hBridge8
  have hInt11 : (2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19572798699990542000748468291509844200384630132604328145569928260339073035235905201 : Int) * (28729666583961841 : Int) * (764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161 : Int) = (562319980765730037209358833371567381029300784123039578116321007018633916197466161522209936477435041 : Int) * 2529514073835369492152205362948525836202091365795825756820826992586106868924298969737559334650517797277554025287798449 * 302417848961972398235889 := rfl
  have hBridge15 : (q11EdgeS003G025082P01LogP5 * (q11EdgeS003G025082P01LogY ^ 2)) = N3.frac (562319980765730037209358833371567381029300784123039578116321007018633916197466161522209936477435041) (764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (562319980765730037209358833371567381029300784123039578116321007018633916197466161522209936477435041 : Int) * 764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161 = (562319980765730037209358833371567381029300784123039578116321007018633916197466161522209936477435041 : Int) * 764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161 := rfl
  have hBridge19 : (q11EdgeS003G025082P01LogP5 * (q11EdgeS003G025082P01LogY ^ 2)) = q11EdgeS003G025082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01LogY ^ 2) 5 q11EdgeS003G025082P01LogP5 q11EdgeS003G025082P01LogP6 q11EdgeS003G025082P01LogP5_exact hBridge19
def q11EdgeS003G025082P01LogPositive : QI := ⟨((1524924553737 : Rat) / 1099511627776), ((1524924553739 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P01LogPositive_exact : logPos q11EdgeS003G025082P01LogArgument q11EdgeS003G025082P01LogK = q11EdgeS003G025082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P01LogArgument q11EdgeS003G025082P01LogK q11EdgeS003G025082P01LogDown q11EdgeS003G025082P01LogUp q11EdgeS003G025082P01LogY q11EdgeS003G025082P01LogH0 q11EdgeS003G025082P01LogP6 q11EdgeS003G025082P01LogPositive
    q11EdgeS003G025082P01LogDown_exact q11EdgeS003G025082P01LogUp_exact q11EdgeS003G025082P01LogY_exact q11EdgeS003G025082P01LogH0_exact q11EdgeS003G025082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P01LogDown = N3.frac (275047405223) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G025082P01LogUp = N3.frac (1100189620893) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P01LogY = N3.frac (169498279) (549925312167) := rfl
  have hBridge7 : q11EdgeS003G025082P01LogH0 = N3.frac (139123278466511461088945583470057764990756802774347201435112519216616341621435693819344452838592963945212724564413241684) (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695) := rfl
  have hBridge8 : q11EdgeS003G025082P01LogP6 = N3.frac (562319980765730037209358833371567381029300784123039578116321007018633916197466161522209936477435041) (764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (275047405223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275047405222 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (549925312167 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549925312166 rfl
  have hInt15 : (0 : Int) * 549925312167 ≤ (169498279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169498279 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G025082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (169498279 : Int) * (139123278466511461088945583470057764990756802774347201435112519216616341621435693819344452838592963945212724564413241684 : Int) * (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 : Int) = (23581156268911451788351742322825639196519728977794275991717902178570898108109419611549821664338172170222607102569069110249061836 : Int) * 549925312167 * 139123274060945322068371294962168920991115025118770416625145484592235877790836443335565763405778478850265471390828914695 := rfl
  have hBridge21 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0) = N3.frac (23581156268911451788351742322825639196519728977794275991717902178570898108109419611549821664338172170222607102569069110249061836) (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (23581156268911451788351742322825639196519728977794275991717902178570898108109419611549821664338172170222607102569069110249061836 : Int) * (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 : Int) = (47162312537822903576703484645651278393039457955588551983435804357141796216218839223099643328676344340445214205138138220498123672 : Int) * 1 * 76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) = N3.frac (47162312537822903576703484645651278393039457955588551983435804357141796216218839223099643328676344340445214205138138220498123672) (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (420676478853649947118946189325708267016520372302203298840768824882712151872225933666096143571762188465033169506269541794349749958482011292346862593370887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (169498279 : Int) * (562319980765730037209358833371567381029300784123039578116321007018633916197466161522209936477435041 : Int) * (420676478853649947118946189325708267016520372302203298840768824882712151872225933666096143571762188465033169506269541794349749958482011292346862593370887 : Int) = (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439 : Int) * 549925312167 * 764970205128328268080366827261602766274982284020200287506306632543509734349998073974173542348374767831844378311416097566978807596324190336161 := rfl
  have hBridge31 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) = N3.frac (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439) (420676478853649947118946189325708267016520372302203298840768824882712151872225933666096143571762188465033169506269541794349749958482011292346862593370887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549925312167 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (169498279 : Int) * (169498279 : Int) * (302417848961972398235889 : Int) = (28729666583961841 : Int) * 549925312167 * 549925312167 := rfl
  have hBridge36 : (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) = N3.frac (28729666583961841) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G025082P01LogY ^ 2) = (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogY) := pow_two q11EdgeS003G025082P01LogY
  have hBridge38 : (q11EdgeS003G025082P01LogY ^ 2) = N3.frac (28729666583961841) (302417848961972398235889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 302417848961972398235889 - (28729666583961841 : Int) * 1) * (302417848961972398235889 : Int) = (302417820232305814274048 : Int) * 1 * 302417848961972398235889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2)) = N3.frac (302417820232305814274048) (302417848961972398235889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (420676478853649947118946189325708267016520372302203298840768824882712151872225933666096143571762188465033169506269541794349749958482011292346862593370887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (302417848961972398235889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (420676438889424890084761167726069866209556080692941741973003385520127039408201596373658922498230104531876974164621312163496169591959664985048906867933184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (302417820232305814274048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439 : Int) * 302417848961972398235889 * (420676438889424890084761167726069866209556080692941741973003385520127039408201596373658922498230104531876974164621312163496169591959664985048906867933184 : Int) = (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439 : Int) * 420676478853649947118946189325708267016520372302203298840768824882712151872225933666096143571762188465033169506269541794349749958482011292346862593370887 * (302417820232305814274048 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))) = N3.frac (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439) (420676438889424890084761167726069866209556080692941741973003385520127039408201596373658922498230104531876974164621312163496169591959664985048906867933184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (420676438889424890084761167726069866209556080692941741973003385520127039408201596373658922498230104531876974164621312163496169591959664985048906867933184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439 : Int) * (210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592 : Int) = (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439 : Int) * 1 * 420676438889424890084761167726069866209556080692941741973003385520127039408201596373658922498230104531876974164621312163496169591959664985048906867933184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2)))) = N3.frac (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439) (210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G025082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G025082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G025082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G025082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1100189620893 : Int) * 274877906944 - (275047405223 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G025082P01LogUp - q11EdgeS003G025082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1100189620892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (275047405223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1100189620892 : Int) = (1 : Int) * 1099511627776 * (275047405223 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G025082P01LogUp - q11EdgeS003G025082P01LogDown) / q11EdgeS003G025082P01LogDown) = N3.frac (1) (1100189620892) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3856200689819728159110310704155640440254264073018632634752531033934497861241847966758540122900442624875538929842362028165381554592963595696281646289387520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((47162312537822903576703484645651278393039457955588551983435804357141796216218839223099643328676344340445214205138138220498123672 : Int) * 210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592 - (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439 : Int) * 76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065) * (3856200689819728159110310704155640440254264073018632634752531033934497861241847966758540122900442624875538929842362028165381554592963595696281646289387520 : Int) = (2377120625800524910480493907089372934744840651994707146976166739981413248725348187711109525487478813787440524374792011093298476109527264907650431112661 : Int) * 76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 * 210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) = N3.frac (2377120625800524910480493907089372934744840651994707146976166739981413248725348187711109525487478813787440524374792011093298476109527264907650431112661) (3856200689819728159110310704155640440254264073018632634752531033934497861241847966758540122900442624875538929842362028165381554592963595696281646289387520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G025082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3856200689819728159110310704155640440254264073018632634752531033934497861241847966758540122900442624875538929842362028165381554592963595696281646289387520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (367755955678913894568472929397167247796465308477271331286671737092447076915917202640394222536129248130372899040447428528345256289764747209194340352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2377120625800524910480493907089372934744840651994707146976166739981413248725348187711109525487478813787440524374792011093298476109527264907650431112661 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3856200689819728159110310704155640440254264073018632634752531033934497861241847966758540122900442624875538929842362028165381554592963595696281646289387520) * (367755955678913894568472929397167247796465308477271331286671737092447076915917202640394222536129248130372899040447428528345256289764747209194340352000000000000000000000 : Int) = (510044707514717299031124104779566168479349380408887605729717235427271297622781414425823721596435936972783838946309621344122296967197374585421192724222959499947136842693 : Int) * 3856200689819728159110310704155640440254264073018632634752531033934497861241847966758540122900442624875538929842362028165381554592963595696281646289387520 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) + ((q11EdgeS003G025082P01LogK : Rat) * L2.lo)) = N3.frac (510044707514717299031124104779566168479349380408887605729717235427271297622781414425823721596435936972783838946309621344122296967197374585421192724222959499947136842693) (367755955678913894568472929397167247796465308477271331286671737092447076915917202640394222536129248130372899040447428528345256289764747209194340352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((47162312537822903576703484645651278393039457955588551983435804357141796216218839223099643328676344340445214205138138220498123672 : Int) * 210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592 + (95312268987104343485592284949928438617003731482205732739602472501205369726500738538750604509624561783794439 : Int) * 76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065) * (11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560 : Int) = (7131361877401574731441481721268118804234532440333710022406283635095584238304292433543791619093037797634296705715045948361134690895077853424747510726273 : Int) * 76507409917660450021567438499332778331424489221843867613787777236175803798622993433351009174480395073382646605422998574537688594065 * 210338219444712445042380583863034933104778040346470870986501692760063519704100798186829461249115052265938487082310656081748084795979832492524453433966592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) = N3.frac (7131361877401574731441481721268118804234532440333710022406283635095584238304292433543791619093037797634296705715045948361134690895077853424747510726273) (11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1100189620892 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7131361877401574731441481721268118804234532440333710022406283635095584238304292433543791619093037797634296705715045948361134690895077853424747510726273 : Int) * 1100189620892 + (1 : Int) * 11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560) * (11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560 : Int) = (7131361887916673083378047662876907380654551664470850192048648442115490219549359487034938071248728680609952853981861540816084934859685560014872141069953 : Int) * 11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560 * 1100189620892 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) + ((q11EdgeS003G025082P01LogUp - q11EdgeS003G025082P01LogDown) / q11EdgeS003G025082P01LogDown)) = N3.frac (7131361887916673083378047662876907380654551664470850192048648442115490219549359487034938071248728680609952853981861540816084934859685560014872141069953) (11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G025082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1103267867036741683705418788191501743389395925431813993860015211277341230747751607921182667608387744391118697121342285585035768869294241627583021056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7131361887916673083378047662876907380654551664470850192048648442115490219549359487034938071248728680609952853981861540816084934859685560014872141069953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560) * (1103267867036741683705418788191501743389395925431813993860015211277341230747751607921182667608387744391118697121342285585035768869294241627583021056000000000000000000000 : Int) = (1530134122545154695018851609123294677535357434395056960426517975647151555210595877982777084118210759301663634608004271180421912481867208817745455516351143931643939851441 : Int) * 11568602069459184477330932112466921320762792219055897904257593101803493583725543900275620368701327874626616789527086084496144663778890787088844938868162560 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) + ((q11EdgeS003G025082P01LogUp - q11EdgeS003G025082P01LogDown) / q11EdgeS003G025082P01LogDown)) + ((q11EdgeS003G025082P01LogK : Rat) * L2.hi)) = N3.frac (1530134122545154695018851609123294677535357434395056960426517975647151555210595877982777084118210759301663634608004271180421912481867208817745455516351143931643939851441) (1103267867036741683705418788191501743389395925431813993860015211277341230747751607921182667608387744391118697121342285585035768869294241627583021056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (367755955678913894568472929397167247796465308477271331286671737092447076915917202640394222536129248130372899040447428528345256289764747209194340352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1524924553737 : Int) * 367755955678913894568472929397167247796465308477271331286671737092447076915917202640394222536129248130372899040447428528345256289764747209194340352000000000000000000000 ≤ (510044707514717299031124104779566168479349380408887605729717235427271297622781414425823721596435936972783838946309621344122296967197374585421192724222959499947136842693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248915398500162082711205789851542759088027963520917119131230631892997687532530651471560356487065905389865970770007185688853908394773126198102569114999415860001681440768 rfl
  have hInt114 : (510044707514717299031124104779566168479349380408887605729717235427271297622781414425823721596435936972783838946309621344122296967197374585421192724222959499947136842693 : Int) * 1099511627776 < ((1524924553737 : Int)+1) * 367755955678913894568472929397167247796465308477271331286671737092447076915917202640394222536129248130372899040447428528345256289764747209194340352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118840557178751811857267139545624488708437344956354212155441105199449389383386551168833866049063342740506928270440242839491347894991621011091771237000584139998318559231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) + ((q11EdgeS003G025082P01LogK : Rat) * L2.lo))) = N3.frac (1524924553737) 1099511627776 := root129_rdn_cert (1524924553737 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1103267867036741683705418788191501743389395925431813993860015211277341230747751607921182667608387744391118697121342285585035768869294241627583021056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1524924553739 : Int)-1) * 1103267867036741683705418788191501743389395925431813993860015211277341230747751607921182667608387744391118697121342285585035768869294241627583021056000000000000000000000 < (1530134122545154695018851609123294677535357434395056960426517975647151555210595877982777084118210759301663634608004271180421912481867208817745455516351143931643939851441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746066307837879918024083054894299335187728871992426540532572238209403527677685771863720703114024174320393803036601881620592586121825133843187340953492781703729529225215 rfl
  have hInt118 : (1530134122545154695018851609123294677535357434395056960426517975647151555210595877982777084118210759301663634608004271180421912481867208817745455516351143931643939851441 : Int) * 1099511627776 ≤ (1524924553739 : Int) * 1103267867036741683705418788191501743389395925431813993860015211277341230747751607921182667608387744391118697121342285585035768869294241627583021056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357201559198861765681335733297202408201667053439387453327442973067937703070065836057461964494363570070724894084740403964443182747469107784395680102507218296270470774784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) + ((q11EdgeS003G025082P01LogUp - q11EdgeS003G025082P01LogDown) / q11EdgeS003G025082P01LogDown)) + ((q11EdgeS003G025082P01LogK : Rat) * L2.hi))) = N3.frac (1524924553739) 1099511627776 := root129_rup_cert (1524924553739 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G025082P01LogPositive.lo = N3.frac (1524924553737) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G025082P01LogPositive.hi = N3.frac (1524924553739) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1524924553737 : Int) * 1099511627776 = (1524924553737 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) + ((q11EdgeS003G025082P01LogK : Rat) * L2.lo))) = q11EdgeS003G025082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1524924553739 : Int) * 1099511627776 = (1524924553739 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P01LogY * q11EdgeS003G025082P01LogP6) / ((1 : Rat) - (q11EdgeS003G025082P01LogY ^ 2))))) + ((q11EdgeS003G025082P01LogUp - q11EdgeS003G025082P01LogDown) / q11EdgeS003G025082P01LogDown)) + ((q11EdgeS003G025082P01LogK : Rat) * L2.hi))) = q11EdgeS003G025082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G025082P01LogValue : QI := ⟨((1524924553737 : Rat) / 1099511627776), ((1524924553739 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P01LogValue_exact : logI q11EdgeS003G025082P01LogArgument = q11EdgeS003G025082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P01LogArgument q11EdgeS003G025082P01LogK q11EdgeS003G025082P01LogPositive q11EdgeS003G025082P01LogValue q11EdgeS003G025082P01LogK_exact q11EdgeS003G025082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P01LogArgument = N3.frac (26276016606849306583912142325557498149448849) (6564955995366247905825700482279184506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6564955995366247905825700482279184506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6564955995366247905825700482279184506249999 rfl
  have hInt7 : (0 : Int) * 6564955995366247905825700482279184506250000 < (26276016606849306583912142325557498149448849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26276016606849306583912142325557498149448848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P01LogPositive.lo = N3.frac (1524924553737) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082P01LogPositive.hi = N3.frac (1524924553739) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082P01LogValue.lo = N3.frac (1524924553737) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082P01LogValue.hi = N3.frac (1524924553739) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1524924553737 : Int) * 1099511627776 = (1524924553737 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082P01LogPositive.lo = q11EdgeS003G025082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1524924553739 : Int) * 1099511627776 = (1524924553739 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082P01LogPositive.hi = q11EdgeS003G025082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P01AtanMagnitude : Rat := ((5045823627472010339543 : Rat) / 903150334825000000000)
def q11EdgeS003G025082P01AtanReduced : Rat := ((903150334825000000000 : Rat) / 5045823627472010339543)
def q11EdgeS003G025082P01AtanRatio : Rat := ((-1433222288172010339543 : Rat) / 21086444844713041358172)
def q11EdgeS003G025082P01AtanDown : Rat := ((-37366293433 : Rat) / 549755813888)
def q11EdgeS003G025082P01AtanUp : Rat := ((-74732586865 : Rat) / 1099511627776)
def q11EdgeS003G025082P01AtanIndex : Nat := 1
theorem q11EdgeS003G025082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P01AtanArgument = q11EdgeS003G025082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P01AtanArgument = N3.frac (5045823627472010339543) (903150334825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (903150334825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903150334824999999999 rfl
  have hInt5 : (0 : Int) * 903150334825000000000 ≤ (5045823627472010339543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5045823627472010339543 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P01AtanMagnitude = N3.frac (5045823627472010339543) (903150334825000000000) := rfl
  have hInt8 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5045823627472010339543 : Int) * 903150334825000000000 = (5045823627472010339543 : Int) * 903150334825000000000 := rfl
  have hBridge11 : q11EdgeS003G025082P01AtanArgument = q11EdgeS003G025082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P01AtanMagnitude = q11EdgeS003G025082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P01AtanMagnitude = N3.frac (5045823627472010339543) (903150334825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (903150334825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903150334824999999999 rfl
  have hInt5 : (1 : Int) * 903150334825000000000 < (5045823627472010339543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4142673292647010339542 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (903150334825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 903150334825000000000 * (5045823627472010339543 : Int) = (903150334825000000000 : Int) * 1 * (5045823627472010339543 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P01AtanMagnitude) = N3.frac (903150334825000000000) (5045823627472010339543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P01AtanReduced = N3.frac (903150334825000000000) (5045823627472010339543) := rfl
  have hInt14 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (903150334825000000000 : Int) * 5045823627472010339543 = (903150334825000000000 : Int) * 5045823627472010339543 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P01AtanMagnitude) = q11EdgeS003G025082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P01AtanIndex_exact : atIdx q11EdgeS003G025082P01AtanReduced = q11EdgeS003G025082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P01AtanReduced = N3.frac (903150334825000000000) (5045823627472010339543) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5045823627472010339543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5045823627472010339542 rfl
  have hInt12 : (1 : Int) * 5045823627472010339543 ≤ (903150334825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2179379051127989660457 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5045823627472010339543 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5045823627472010339542 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (903150334825000000000 : Int) * 8 < (3 : Int) * 5045823627472010339543 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7912268203816031018628 rfl
  have hBridge25 : q11EdgeS003G025082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P01AtanIndex]
theorem q11EdgeS003G025082P01AtanRatio_exact : (q11EdgeS003G025082P01AtanReduced - (q11EdgeS003G025082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P01AtanReduced * ((q11EdgeS003G025082P01AtanIndex : Rat) / 4)) = q11EdgeS003G025082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P01AtanReduced = N3.frac (903150334825000000000) (5045823627472010339543) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20183294509888041358172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((903150334825000000000 : Int) * 4 - (1 : Int) * 5045823627472010339543) * (20183294509888041358172 : Int) = (-1433222288172010339543 : Int) * 5045823627472010339543 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P01AtanReduced - ((q11EdgeS003G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1433222288172010339543) (20183294509888041358172) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (903150334825000000000 : Int) * (1 : Int) * (5045823627472010339543 : Int) = (225787583706250000000 : Int) * 5045823627472010339543 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P01AtanReduced * ((q11EdgeS003G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (225787583706250000000) (5045823627472010339543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5045823627472010339543 + (225787583706250000000 : Int) * 1) * (5045823627472010339543 : Int) = (5271611211178260339543 : Int) * 1 * 5045823627472010339543 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P01AtanReduced * ((q11EdgeS003G025082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5271611211178260339543) (5045823627472010339543) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20183294509888041358172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5045823627472010339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21086444844713041358172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5271611211178260339543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1433222288172010339543 : Int) * 5045823627472010339543 * (21086444844713041358172 : Int) = (-1433222288172010339543 : Int) * 20183294509888041358172 * (5271611211178260339543 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P01AtanReduced - ((q11EdgeS003G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P01AtanReduced * ((q11EdgeS003G025082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1433222288172010339543) (21086444844713041358172) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P01AtanRatio = N3.frac (-1433222288172010339543) (21086444844713041358172) := rfl
  have hInt35 : (21086444844713041358172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21086444844713041358172 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1433222288172010339543 : Int) * 21086444844713041358172 = (-1433222288172010339543 : Int) * 21086444844713041358172 := rfl
  have hBridge38 : ((q11EdgeS003G025082P01AtanReduced - ((q11EdgeS003G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P01AtanReduced * ((q11EdgeS003G025082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P01AtanDown_exact : rdn q11EdgeS003G025082P01AtanRatio = q11EdgeS003G025082P01AtanDown := by
  have hBridge1 : q11EdgeS003G025082P01AtanRatio = N3.frac (-1433222288172010339543) (21086444844713041358172) := rfl
  have hInt2 : 0 < (21086444844713041358172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-74732586866 : Int) * 21086444844713041358172 ≤ (-1433222288172010339543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19784804229413219022584 rfl
  have hInt4 : (-1433222288172010339543 : Int) * 1099511627776 < ((-74732586866 : Int)+1) * 21086444844713041358172 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1301640615299822335587 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P01AtanRatio) = N3.frac (-74732586866) 1099511627776 := root129_rdn_cert (-74732586866 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-74732586866 : Int) * 549755813888 = (-37366293433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P01AtanRatio) = q11EdgeS003G025082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P01AtanUp_exact : rup q11EdgeS003G025082P01AtanRatio = q11EdgeS003G025082P01AtanUp := by
  have hBridge1 : q11EdgeS003G025082P01AtanRatio = N3.frac (-1433222288172010339543) (21086444844713041358172) := rfl
  have hInt2 : 0 < (21086444844713041358172 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-74732586865 : Int)-1) * 21086444844713041358172 < (-1433222288172010339543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19784804229413219022583 rfl
  have hInt4 : (-1433222288172010339543 : Int) * 1099511627776 ≤ (-74732586865 : Int) * 21086444844713041358172 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1301640615299822335588 rfl
  have hBridge5 : (rup q11EdgeS003G025082P01AtanRatio) = N3.frac (-74732586865) 1099511627776 := root129_rup_cert (-74732586865 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P01AtanUp = N3.frac (-74732586865) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-74732586865 : Int) * 1099511627776 = (-74732586865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P01AtanRatio) = q11EdgeS003G025082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P01AtanH0 : Rat := ((1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331 : Rat) / (495 * 2 ^ 390))
def q11EdgeS003G025082P01AtanH1 : Rat := ((1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541 : Rat) / (495 * 2 ^ 312))
def q11EdgeS003G025082P01AtanH2 : Rat := ((2724105083005490015505569069165164424776414474146350619052468493513836291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G025082P01AtanH3 : Rat := ((9010671152481691288223104047553859833565924313055 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G025082P01AtanH4 : Rat := ((3311979844975940700112583 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G025082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P01AtanP1 : Rat := ((1396239884921058925489 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G025082P01AtanP2 : Rat := ((1949485816244371871412201550774951253889121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G025082P01AtanP3 : Rat := ((2721949851728278408559522466765296486196476931065431020606705169 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G025082P01AtanP4 : Rat := ((3800494947737984850354643236675444124650375246570107767286409854579420875827762152641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G025082P01AtanP5 : Rat := ((5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G025082P01AtanP6 : Rat := ((7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G025082P01AtanH6_exact : hsum (-q11EdgeS003G025082P01AtanDown ^ 2) 6 0 = q11EdgeS003G025082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge8 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (-1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P01AtanH5_exact : hsum (-q11EdgeS003G025082P01AtanDown ^ 2) 5 1 = q11EdgeS003G025082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge8 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (-1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1396239884921058925489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH6)) = q11EdgeS003G025082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P01AtanDown ^ 2) 5 0 q11EdgeS003G025082P01AtanH6 q11EdgeS003G025082P01AtanH5 q11EdgeS003G025082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b8e14a9ba1efabed : q11EdgeS003G025082P01AtanH4 = N3.frac (3311979844975940700112583) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanH4_exact : hsum (-q11EdgeS003G025082P01AtanDown ^ 2) 4 2 = q11EdgeS003G025082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge8 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (-1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P01AtanH4 = N3.frac (3311979844975940700112583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b8e14a9ba1efabed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1396239884921058925489 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1396239884921058925489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH5) = N3.frac (-1396239884921058925489) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1396239884921058925489 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311979844975940700112583 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH5)) = N3.frac (3311979844975940700112583) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311979844975940700112583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311979844975940700112583 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH5)) = q11EdgeS003G025082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P01AtanDown ^ 2) 4 1 q11EdgeS003G025082P01AtanH5 q11EdgeS003G025082P01AtanH4 q11EdgeS003G025082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_86b3d0b477505fe2 : q11EdgeS003G025082P01AtanH3 = N3.frac (9010671152481691288223104047553859833565924313055) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanH3_exact : hsum (-q11EdgeS003G025082P01AtanDown ^ 2) 3 3 = q11EdgeS003G025082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge8 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (-1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P01AtanH3 = N3.frac (9010671152481691288223104047553859833565924313055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_86b3d0b477505fe2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P01AtanH4 = N3.frac (3311979844975940700112583) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b8e14a9ba1efabed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1396239884921058925489 : Int) * (3311979844975940700112583 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4624318357610074023170836411163050079308328087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH4) = N3.frac (-4624318357610074023170836411163050079308328087) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4624318357610074023170836411163050079308328087 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9010671152481691288223104047553859833565924313055 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH4)) = N3.frac (9010671152481691288223104047553859833565924313055) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9010671152481691288223104047553859833565924313055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9010671152481691288223104047553859833565924313055 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH4)) = q11EdgeS003G025082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P01AtanDown ^ 2) 3 2 q11EdgeS003G025082P01AtanH4 q11EdgeS003G025082P01AtanH3 q11EdgeS003G025082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ac93324ad74f7d6 : q11EdgeS003G025082P01AtanH2 = N3.frac (2724105083005490015505569069165164424776414474146350619052468493513836291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanH2_exact : hsum (-q11EdgeS003G025082P01AtanDown ^ 2) 2 4 = q11EdgeS003G025082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge8 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (-1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P01AtanH2 = N3.frac (2724105083005490015505569069165164424776414474146350619052468493513836291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1ac93324ad74f7d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P01AtanH3 = N3.frac (9010671152481691288223104047553859833565924313055) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_86b3d0b477505fe2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1396239884921058925489 : Int) * (9010671152481691288223104047553859833565924313055 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-1797294064714648863718850459307530878844935766624491358378219822136985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH3) = N3.frac (-1797294064714648863718850459307530878844935766624491358378219822136985) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-1797294064714648863718850459307530878844935766624491358378219822136985 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2724105083005490015505569069165164424776414474146350619052468493513836291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH3)) = N3.frac (2724105083005490015505569069165164424776414474146350619052468493513836291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2724105083005490015505569069165164424776414474146350619052468493513836291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2724105083005490015505569069165164424776414474146350619052468493513836291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH3)) = q11EdgeS003G025082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P01AtanDown ^ 2) 2 3 q11EdgeS003G025082P01AtanH3 q11EdgeS003G025082P01AtanH2 q11EdgeS003G025082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_26a180eb82a5b397 : q11EdgeS003G025082P01AtanH1 = N3.frac (1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanH1_exact : hsum (-q11EdgeS003G025082P01AtanDown ^ 2) 1 5 = q11EdgeS003G025082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge8 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (-1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P01AtanH1 = N3.frac (1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26a180eb82a5b397
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P01AtanH2 = N3.frac (2724105083005490015505569069165164424776414474146350619052468493513836291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1ac93324ad74f7d6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1396239884921058925489 : Int) * (2724105083005490015505569069165164424776414474146350619052468493513836291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-3803504167608457051284813746854634549231487938672594671996491471012530137289710864142713121299 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH2) = N3.frac (-3803504167608457051284813746854634549231487938672594671996491471012530137289710864142713121299) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-3803504167608457051284813746854634549231487938672594671996491471012530137289710864142713121299 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH2)) = N3.frac (1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH2)) = q11EdgeS003G025082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P01AtanDown ^ 2) 1 4 q11EdgeS003G025082P01AtanH2 q11EdgeS003G025082P01AtanH1 q11EdgeS003G025082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c57e044e582bcdc9 : q11EdgeS003G025082P01AtanH0 = N3.frac (1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanH0_exact : hsum (-q11EdgeS003G025082P01AtanDown ^ 2) 0 6 = q11EdgeS003G025082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge8 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (-1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P01AtanH0 = N3.frac (1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c57e044e582bcdc9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P01AtanH1 = N3.frac (1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_26a180eb82a5b397
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1396239884921058925489 : Int) * (1372906890078290619492381520307739501815792911236513760957932669820652527494763768642844569474541 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-1916907358210241390450285905873742928033787261905866653398354158800473849989415010252447284933229677761903542801475549 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH1) = N3.frac (-1916907358210241390450285905873742928033787261905866653398354158800473849989415010252447284933229677761903542801475549) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-1916907358210241390450285905873742928033787261905866653398354158800473849989415010252447284933229677761903542801475549 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH1)) = N3.frac (1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P01AtanDown ^ 2)) * q11EdgeS003G025082P01AtanH1)) = q11EdgeS003G025082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P01AtanDown ^ 2) 0 5 q11EdgeS003G025082P01AtanH1 q11EdgeS003G025082P01AtanH0 q11EdgeS003G025082P01AtanH1_exact hBridge33
theorem q11EdgeS003G025082P01AtanP0_exact : (q11EdgeS003G025082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f54dab7de2da6e2b : q11EdgeS003G025082P01AtanP1 = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanP1_exact : (q11EdgeS003G025082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P01AtanP1 = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f54dab7de2da6e2b
  have hBridge2 : q11EdgeS003G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge10 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1396239884921058925489 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P01AtanP0 * (q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1396239884921058925489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1396239884921058925489 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P01AtanP0 * (q11EdgeS003G025082P01AtanDown ^ 2)) = q11EdgeS003G025082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01AtanDown ^ 2) 0 q11EdgeS003G025082P01AtanP0 q11EdgeS003G025082P01AtanP1 q11EdgeS003G025082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_67a926baeba3fecc : q11EdgeS003G025082P01AtanP2 = N3.frac (1949485816244371871412201550774951253889121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanP2_exact : (q11EdgeS003G025082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P01AtanP2 = N3.frac (1949485816244371871412201550774951253889121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67a926baeba3fecc
  have hBridge2 : q11EdgeS003G025082P01AtanP1 = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f54dab7de2da6e2b
  have hBridge3 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge10 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1396239884921058925489 : Int) * (1396239884921058925489 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1949485816244371871412201550774951253889121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P01AtanP1 * (q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (1949485816244371871412201550774951253889121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1949485816244371871412201550774951253889121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1949485816244371871412201550774951253889121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P01AtanP1 * (q11EdgeS003G025082P01AtanDown ^ 2)) = q11EdgeS003G025082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01AtanDown ^ 2) 1 q11EdgeS003G025082P01AtanP1 q11EdgeS003G025082P01AtanP2 q11EdgeS003G025082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_857a47634a68a10c : q11EdgeS003G025082P01AtanP3 = N3.frac (2721949851728278408559522466765296486196476931065431020606705169) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanP3_exact : (q11EdgeS003G025082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P01AtanP3 = N3.frac (2721949851728278408559522466765296486196476931065431020606705169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_857a47634a68a10c
  have hBridge2 : q11EdgeS003G025082P01AtanP2 = N3.frac (1949485816244371871412201550774951253889121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_67a926baeba3fecc
  have hBridge3 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge10 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1949485816244371871412201550774951253889121 : Int) * (1396239884921058925489 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2721949851728278408559522466765296486196476931065431020606705169 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P01AtanP2 * (q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (2721949851728278408559522466765296486196476931065431020606705169) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2721949851728278408559522466765296486196476931065431020606705169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2721949851728278408559522466765296486196476931065431020606705169 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P01AtanP2 * (q11EdgeS003G025082P01AtanDown ^ 2)) = q11EdgeS003G025082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01AtanDown ^ 2) 2 q11EdgeS003G025082P01AtanP2 q11EdgeS003G025082P01AtanP3 q11EdgeS003G025082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f0d763bf8bd62812 : q11EdgeS003G025082P01AtanP4 = N3.frac (3800494947737984850354643236675444124650375246570107767286409854579420875827762152641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanP4_exact : (q11EdgeS003G025082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P01AtanP4 = N3.frac (3800494947737984850354643236675444124650375246570107767286409854579420875827762152641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0d763bf8bd62812
  have hBridge2 : q11EdgeS003G025082P01AtanP3 = N3.frac (2721949851728278408559522466765296486196476931065431020606705169) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_857a47634a68a10c
  have hBridge3 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge10 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2721949851728278408559522466765296486196476931065431020606705169 : Int) * (1396239884921058925489 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3800494947737984850354643236675444124650375246570107767286409854579420875827762152641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P01AtanP3 * (q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (3800494947737984850354643236675444124650375246570107767286409854579420875827762152641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3800494947737984850354643236675444124650375246570107767286409854579420875827762152641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3800494947737984850354643236675444124650375246570107767286409854579420875827762152641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P01AtanP3 * (q11EdgeS003G025082P01AtanDown ^ 2)) = q11EdgeS003G025082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01AtanDown ^ 2) 3 q11EdgeS003G025082P01AtanP3 q11EdgeS003G025082P01AtanP4 q11EdgeS003G025082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af984163d9753ea6 : q11EdgeS003G025082P01AtanP5 = N3.frac (5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanP5_exact : (q11EdgeS003G025082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P01AtanP5 = N3.frac (5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af984163d9753ea6
  have hBridge2 : q11EdgeS003G025082P01AtanP4 = N3.frac (3800494947737984850354643236675444124650375246570107767286409854579420875827762152641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f0d763bf8bd62812
  have hBridge3 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge10 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3800494947737984850354643236675444124650375246570107767286409854579420875827762152641 : Int) * (1396239884921058925489 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P01AtanP4 * (q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P01AtanP4 * (q11EdgeS003G025082P01AtanDown ^ 2)) = q11EdgeS003G025082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01AtanDown ^ 2) 4 q11EdgeS003G025082P01AtanP4 q11EdgeS003G025082P01AtanP5 q11EdgeS003G025082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6cef017ed62e9aad : q11EdgeS003G025082P01AtanP6 = N3.frac (7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanP6_exact : (q11EdgeS003G025082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P01AtanP6 = N3.frac (7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6cef017ed62e9aad
  have hBridge2 : q11EdgeS003G025082P01AtanP5 = N3.frac (5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af984163d9753ea6
  have hBridge3 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37366293433 : Int) * (-37366293433 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1396239884921058925489 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P01AtanDown ^ 2) = (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanDown) := pow_two q11EdgeS003G025082P01AtanDown
  have hBridge10 : (q11EdgeS003G025082P01AtanDown ^ 2) = N3.frac (1396239884921058925489) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5306402628472749822742845969014914810404547156909851469269982782978180998424315169884874035390981063566449 : Int) * (1396239884921058925489 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P01AtanP5 * (q11EdgeS003G025082P01AtanDown ^ 2)) = N3.frac (7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P01AtanP5 * (q11EdgeS003G025082P01AtanDown ^ 2)) = q11EdgeS003G025082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P01AtanDown ^ 2) 5 q11EdgeS003G025082P01AtanP5 q11EdgeS003G025082P01AtanP6 q11EdgeS003G025082P01AtanP5_exact hBridge19
def q11EdgeS003G025082P01AtanSeries : QI := ⟨((-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191 : Rat) / (6435 * 2 ^ 507)), ((-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS003G025082P01AtanShifted : QI := ⟨((45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721 : Rat) / (613689422607421875 * 2 ^ 507)), ((45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G025082P01AtanPositive : QI := ⟨((358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633 : Rat) / (613689422607421875 * 2 ^ 507)), ((358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G025082P01AtanValue : QI := ⟨((766184879931 : Rat) / 549755813888), ((191546219983 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f05ed0d99c2d4daf : q11EdgeS003G025082P01AtanSeries.lo = N3.frac (-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31ac8b9dc1578e45 : q11EdgeS003G025082P01AtanSeries.hi = N3.frac (-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanSeries_exact : atser q11EdgeS003G025082P01AtanRatio = q11EdgeS003G025082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P01AtanRatio q11EdgeS003G025082P01AtanDown q11EdgeS003G025082P01AtanUp q11EdgeS003G025082P01AtanH0 q11EdgeS003G025082P01AtanP6 q11EdgeS003G025082P01AtanSeries
    q11EdgeS003G025082P01AtanDown_exact q11EdgeS003G025082P01AtanUp_exact q11EdgeS003G025082P01AtanH0_exact q11EdgeS003G025082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P01AtanDown = N3.frac (-37366293433) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082P01AtanUp = N3.frac (-74732586865) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P01AtanH0 = N3.frac (1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c57e044e582bcdc9
  have hBridge7 : q11EdgeS003G025082P01AtanP6 = N3.frac (7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6cef017ed62e9aad
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-37366293433 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37366293432 rfl
  have hBridge11 : q11EdgeS003G025082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-37366293433 : Int) * (1246338648943566860054549704466675942416892352826439483787203580887703991871042217159351507669820897822992071190118455331 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (-46571055673314094750452750643785244034471410871686504671809695133958297981898810181907236155581477746609432626122391731926849141323 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanH0) = N3.frac (-46571055673314094750452750643785244034471410871686504671809695133958297981898810181907236155581477746609432626122391731926849141323) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G025082P01AtanDown) = N3.frac (37366293433) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-37366293433) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (37366293433 : Int) * (7409010995323596812860608046459893172131839338522425175653768001511850857102383265319953748993759865711547754461975922091318561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (276847278899584909298333068390821265135711486885241559764265262756597806753420205215574084414889259628116368729818427345844956372205309913 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G025082P01AtanDown) * q11EdgeS003G025082P01AtanP6) = N3.frac (276847278899584909298333068390821265135711486885241559764265262756597806753420205215574084414889259628116368729818427345844956372205309913) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (276847278899584909298333068390821265135711486885241559764265262756597806753420205215574084414889259628116368729818427345844956372205309913 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (276847278899584909298333068390821265135711486885241559764265262756597806753420205215574084414889259628116368729818427345844956372205309913 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G025082P01AtanDown) * q11EdgeS003G025082P01AtanP6) / (13 : Rat)) = N3.frac (276847278899584909298333068390821265135711486885241559764265262756597806753420205215574084414889259628116368729818427345844956372205309913) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-46571055673314094750452750643785244034471410871686504671809695133958297981898810181907236155581477746609432626122391731926849141323 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (276847278899584909298333068390821265135711486885241559764265262756597806753420205215574084414889259628116368729818427345844956372205309913 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanH0) - (((-q11EdgeS003G025082P01AtanDown) * q11EdgeS003G025082P01AtanP6) / (13 : Rat))) = N3.frac (-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-46571055673314094750452750643785244034471410871686504671809695133958297981898810181907236155581477746609432626122391731926849141323 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (276847278899584909298333068390821265135711486885241559764265262756597806753420205215574084414889259628116368729818427345844956372205309913 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-182978092863084108811484051890309655283036440900920028096952376027393954680050997632950846514489731426817120323093555183936323243904879156469048731752553321 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanH0) + (((-q11EdgeS003G025082P01AtanDown) * q11EdgeS003G025082P01AtanP6) / (13 : Rat))) = N3.frac (-182978092863084108811484051890309655283036440900920028096952376027393954680050997632950846514489731426817120323093555183936323243904879156469048731752553321) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-74732586865 : Int) * 549755813888 - (-37366293433 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G025082P01AtanUp - q11EdgeS003G025082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-182978092863084108811484051890309655283036440900920028096952376027393954680050997632950846514489731426817120323093555183936323243904879156469048731752553321 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanH0) + (((-q11EdgeS003G025082P01AtanDown) * q11EdgeS003G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P01AtanUp - q11EdgeS003G025082P01AtanDown)) = N3.frac (-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G025082P01AtanSeries.lo = N3.frac (-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f05ed0d99c2d4daf
  have hBridge53 : q11EdgeS003G025082P01AtanSeries.hi = N3.frac (-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31ac8b9dc1578e45
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanH0) - (((-q11EdgeS003G025082P01AtanDown) * q11EdgeS003G025082P01AtanP6) / (13 : Rat))) = q11EdgeS003G025082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G025082P01AtanDown * q11EdgeS003G025082P01AtanH0) + (((-q11EdgeS003G025082P01AtanDown) * q11EdgeS003G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P01AtanUp - q11EdgeS003G025082P01AtanDown)) = q11EdgeS003G025082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1fd5cfcb81c64e28 : q11EdgeS003G025082P01AtanShifted.lo = N3.frac (45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd5961a7dc6015fb : q11EdgeS003G025082P01AtanShifted.hi = N3.frac (45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanShifted_exact : atanS q11EdgeS003G025082P01AtanReduced = q11EdgeS003G025082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P01AtanReduced q11EdgeS003G025082P01AtanRatio q11EdgeS003G025082P01AtanIndex q11EdgeS003G025082P01AtanSeries q11EdgeS003G025082P01AtanShifted
    q11EdgeS003G025082P01AtanIndex_exact q11EdgeS003G025082P01AtanRatio_exact q11EdgeS003G025082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P01AtanSeries.lo = N3.frac (-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f05ed0d99c2d4daf
  have hBridge9 : q11EdgeS003G025082P01AtanSeries.hi = N3.frac (-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_31ac8b9dc1578e45
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-182978092863084382890290162479369860632774147813972512451324392416538121302661126664779532400492894845160691063460587019141365764147951542975857215009367191 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P01AtanSeries.lo) = N3.frac (45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (-182978092860631905207811760629452651111439880210308183730735446174393628137669495296609880722805872811922885602095815156865247606901435830846951549630241641 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P01AtanSeries.hi) = N3.frac (45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P01AtanShifted.lo = N3.frac (45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fd5cfcb81c64e28
  have hBridge21 : q11EdgeS003G025082P01AtanShifted.hi = N3.frac (45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd5961a7dc6015fb
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P01AtanSeries.lo) = q11EdgeS003G025082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P01AtanSeries.hi) = q11EdgeS003G025082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_373faeb2811745d0 : q11EdgeS003G025082P01AtanPositive.lo = N3.frac (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af287617c8b613c4 : q11EdgeS003G025082P01AtanPositive.hi = N3.frac (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P01AtanPositive_exact : atanP q11EdgeS003G025082P01AtanMagnitude = q11EdgeS003G025082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P01AtanMagnitude q11EdgeS003G025082P01AtanReduced q11EdgeS003G025082P01AtanShifted q11EdgeS003G025082P01AtanPositive
    q11EdgeS003G025082P01AtanReduced_exact q11EdgeS003G025082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P01AtanMagnitude = N3.frac (5045823627472010339543) (903150334825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (903150334825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903150334824999999999 rfl
  have hInt7 : (1 : Int) * 903150334825000000000 < (5045823627472010339543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4142673292647010339542 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P01AtanShifted.lo = N3.frac (45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fd5cfcb81c64e28
  have hBridge24 : q11EdgeS003G025082P01AtanShifted.hi = N3.frac (45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd5961a7dc6015fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (45541748065724735693394160846049966218673483041115434315720678923001502121518441503781787671626864706330205772895784405015101296193577201681620480264784247712087715724007 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P01AtanShifted.hi) = N3.frac (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (45541748065490849195145979064115132902603003096635468871157332662633727503694380468976823734961117377765532417730419821560949871288668728599397560312147976130406341821721 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P01AtanShifted.lo) = N3.frac (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P01AtanPositive.lo = N3.frac (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_373faeb2811745d0
  have hBridge46 : q11EdgeS003G025082P01AtanPositive.hi = N3.frac (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af287617c8b613c4
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P01AtanShifted.hi) = q11EdgeS003G025082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P01AtanShifted.lo) = q11EdgeS003G025082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P01AtanValue_exact : atanI q11EdgeS003G025082P01AtanArgument = q11EdgeS003G025082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P01AtanArgument q11EdgeS003G025082P01AtanMagnitude q11EdgeS003G025082P01AtanPositive q11EdgeS003G025082P01AtanValue
    q11EdgeS003G025082P01AtanMagnitude_exact q11EdgeS003G025082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P01AtanArgument = N3.frac (5045823627472010339543) (903150334825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (903150334825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 903150334824999999999 rfl
  have hInt7 : (0 : Int) * 903150334825000000000 ≤ (5045823627472010339543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5045823627472010339543 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P01AtanPositive.lo = N3.frac (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_373faeb2811745d0
  have hBridge10 : q11EdgeS003G025082P01AtanPositive.hi = N3.frac (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af287617c8b613c4
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1532369759862 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23661467296869679067961073583253145497696711608775203743024861100326352058816045246919449084720804566883178702467531850242827834239170907266094511973107423147272551006208 rfl
  have hInt13 : (358360542992807925613333110147696519149097038965230941205480882298270420907651160418103779217670836038066362760827937246948996350634898234407661257643539973540090711524633 : Int) * 1099511627776 < ((1532369759862 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 233470717295557969046478327040350376774203820206253140010942179350096267324290409351149924012412902113609445960140488864409431026512446576842414704794892576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P01AtanPositive.lo) = N3.frac (1532369759862) 1099511627776 := root129_rdn_cert (1532369759862 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1532369759864 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23690208521728088615133675576611939469365582865945313277061457010841299748377531662428225494332081519002666810958597439310048511421315797678092378324448891136250147241983 rfl
  have hInt17 : (358360542993041812112866952852593490705739715912828924261403731217713337244245056655160856251252115639621382981478970363805610898852846811063145471899934332542314631510759 : Int) * 1099511627776 ≤ (1532369759864 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 233441976070699559499305725046991582802534948949083030476905583439581319634728922935641147602801625161489957851649423275342210349330301686430416838443551108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G025082P01AtanPositive.hi) = N3.frac (1532369759864) 1099511627776 := root129_rup_cert (1532369759864 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P01AtanValue.lo = N3.frac (766184879931) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G025082P01AtanValue.hi = N3.frac (191546219983) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1532369759862 : Int) * 549755813888 = (766184879931 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P01AtanPositive.lo) = q11EdgeS003G025082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1532369759864 : Int) * 137438953472 = (191546219983 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P01AtanPositive.hi) = q11EdgeS003G025082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P01 : EV := ⟨⟨((-123616116733 : Rat) / 1099511627776), ((-61808058365 : Rat) / 549755813888)⟩, ⟨((1524924553737 : Rat) / 2199023255552), ((1524924553739 : Rat) / 2199023255552)⟩, ⟨((766184879931 : Rat) / 549755813888), ((191546219983 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G025082P01AtU_exact : edge q11EdgeS003G025082P01U q11EdgeS003G025082Y = q11EdgeS003G025082P01 := by
  refine q11Edge082_exact q11EdgeS003G025082P01U q11EdgeS003G025082Y q11EdgeS003G025082P01LogArgument q11EdgeS003G025082P01AtanArgument q11EdgeS003G025082P01LogValue q11EdgeS003G025082P01AtanValue q11EdgeS003G025082P01
    q11EdgeS003G025082P01LogArgument_exact q11EdgeS003G025082P01AtanArgument_exact q11EdgeS003G025082P01LogValue_exact q11EdgeS003G025082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P01U = N3.frac (5045823627472010339543) (2562217007859843222500) := rfl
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
  have hInt17 : 0 < (2562217007859843222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562217007859843222499 rfl
  have hInt18 : (0 : Int) * 2562217007859843222500 ≤ (5045823627472010339543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5045823627472010339543 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P01LogValue.lo = N3.frac (1524924553737) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082P01LogValue.hi = N3.frac (1524924553739) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1524924553737 : Int) * (2199023255552 : Int) = (1524924553737 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.lo) = N3.frac (1524924553737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1524924553739 : Int) * (2199023255552 : Int) = (1524924553739 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.hi) = N3.frac (1524924553739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P01AtanValue.lo = N3.frac (766184879931) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G025082P01AtanValue.hi = N3.frac (191546219983) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1524924553737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-674098701815 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.lo) - (1 : Rat)) = N3.frac (-674098701815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1126874957210931363054054539264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5045823627472010339543 : Int) * (-674098701815 : Int) * (1126874957210931363054054539264000 : Int) = (-680276631373267268026838732074109 : Int) * 2562217007859843222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.lo) - (1 : Rat))) = N3.frac (-680276631373267268026838732074109) (1126874957210931363054054539264000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (766184879931 : Int) * (4401855301605200636929900544 : Int) = (2162437908898547102803359375 : Int) * 1024886803143937289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P01AtanValue.lo) = N3.frac (2162437908898547102803359375) (4401855301605200636929900544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1126874957210931363054054539264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1126874957210931363054054539264000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-680276631373267268026838732074109 : Int) * 4401855301605200636929900544 + (2162437908898547102803359375 : Int) * 1126874957210931363054054539264000) * (1126874957210931363054054539264000 : Int) = (-126692526695239209709178732074109 : Int) * 1126874957210931363054054539264000 * 4401855301605200636929900544 := rfl
  have hBridge57 : ((q11EdgeS003G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P01AtanValue.lo)) = N3.frac (-126692526695239209709178732074109) (1126874957210931363054054539264000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1524924553739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-674098701813 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.hi) - (1 : Rat)) = N3.frac (-674098701813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2562217007859843222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5045823627472010339543 : Int) * (-674098701813 : Int) * (5634374786054656815270272696320000 : Int) = (-3401383156856244692879249639691459 : Int) * 2562217007859843222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.hi) - (1 : Rat))) = N3.frac (-3401383156856244692879249639691459) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1100463825401300159232475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (191546219983 : Int) * (1100463825401300159232475136 : Int) = (540609477225342361899921875 : Int) * 1024886803143937289 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P01AtanValue.hi) = N3.frac (540609477225342361899921875) (1100463825401300159232475136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1100463825401300159232475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5634374786054656815270272696320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3401383156856244692879249639691459 : Int) * 1100463825401300159232475136 + (540609477225342361899921875 : Int) * 5634374786054656815270272696320000) * (5634374786054656815270272696320000 : Int) = (-633462633462491799951649639691459 : Int) * 5634374786054656815270272696320000 * 1100463825401300159232475136 := rfl
  have hBridge77 : ((q11EdgeS003G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P01AtanValue.hi)) = N3.frac (-633462633462491799951649639691459) (5634374786054656815270272696320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1126874957210931363054054539264000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-123616116733 : Int) * 1126874957210931363054054539264000 ≤ (-126692526695239209709178732074109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344074141901878043683788649660416 rfl
  have hInt80 : (-126692526695239209709178732074109 : Int) * 1099511627776 < ((-123616116733 : Int)+1) * 1126874957210931363054054539264000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782800815309053319370265889603583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P01AtanValue.lo))) = N3.frac (-123616116733) 1099511627776 := root129_rdn_cert (-123616116733 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5634374786054656815270272696320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-123616116730 : Int)-1) * 5634374786054656815270272696320000 < (-633462633462491799951649639691459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5519601816704279508895250635554815 rfl
  have hInt84 : (-633462633462491799951649639691459 : Int) * 1099511627776 ≤ (-123616116730 : Int) * 5634374786054656815270272696320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114772969350377306375022060765184 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P01AtanValue.hi))) = N3.frac (-123616116730) 1099511627776 := root129_rup_cert (-123616116730 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P01.g.lo = N3.frac (-123616116733) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-123616116733 : Int) * 1099511627776 = (-123616116733 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P01AtanValue.lo))) = q11EdgeS003G025082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P01.g.hi = N3.frac (-61808058365) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-123616116730 : Int) * 549755813888 = (-61808058365 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P01AtanValue.hi))) = q11EdgeS003G025082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P01.l.lo = N3.frac (1524924553737) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1524924553737 : Int) * 2199023255552 = (1524924553737 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.lo) = q11EdgeS003G025082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P01.l.hi = N3.frac (1524924553739) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1524924553739 : Int) * 2199023255552 = (1524924553739 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P01LogValue.hi) = q11EdgeS003G025082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P01.a.lo = N3.frac (766184879931) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (766184879931 : Int) * 549755813888 = (766184879931 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G025082P01AtanValue.lo = q11EdgeS003G025082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P01.a.hi = N3.frac (191546219983) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (191546219983 : Int) * 137438953472 = (191546219983 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G025082P01AtanValue.hi = q11EdgeS003G025082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P01_exact : edge (q11EdgeS003G025082X - pinnedEdge 1) q11EdgeS003G025082Y = q11EdgeS003G025082P01 := by
  rw [q11EdgeS003G025082P01U_exact]
  exact q11EdgeS003G025082P01AtU_exact

end Li2Lean.P0.Q11Data
end
