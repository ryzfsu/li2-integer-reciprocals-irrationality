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
def q11EdgeS003G025082P08U : Rat := ((5607767491189295039711 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082P08LogArgument : Rat := ((34709778344417518651956132282261189066963521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082P08AtanArgument : Rat := ((5607767491189295039711 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082P08U_exact : q11EdgeS003G025082X - pinnedEdge 8 = q11EdgeS003G025082P08U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (40 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (5607767491189295039711 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 8) = N3.frac (5607767491189295039711) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P08U = N3.frac (5607767491189295039711) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5607767491189295039711 : Int) * 5124434015719686445000 = (5607767491189295039711 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 8) = q11EdgeS003G025082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P08LogArgument_exact : q11EdgeS003G025082P08U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P08LogArgument := by
  have hBridge1 : q11EdgeS003G025082P08U = N3.frac (5607767491189295039711) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5607767491189295039711 : Int) * (5607767491189295039711 : Int) * (26259823981464991623302801929116738025000000 : Int) = (31447056235239480220833632282261189066963521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082P08U * q11EdgeS003G025082P08U) = N3.frac (31447056235239480220833632282261189066963521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08U ^ 2) = (q11EdgeS003G025082P08U * q11EdgeS003G025082P08U) := pow_two q11EdgeS003G025082P08U
  have hBridge8 : (q11EdgeS003G025082P08U ^ 2) = N3.frac (31447056235239480220833632282261189066963521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((31447056235239480220833632282261189066963521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (34709778344417518651956132282261189066963521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P08U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P08LogArgument = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34709778344417518651956132282261189066963521 : Int) * 26259823981464991623302801929116738025000000 = (34709778344417518651956132282261189066963521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082P08U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P08AtanArgument_exact : q11EdgeS003G025082P08U / q11EdgeS003G025082Y = q11EdgeS003G025082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P08U = N3.frac (5607767491189295039711) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5607767491189295039711 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (5607767491189295039711 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P08U / q11EdgeS003G025082Y) = N3.frac (5607767491189295039711) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P08AtanArgument = N3.frac (5607767491189295039711) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5607767491189295039711 : Int) * 1806300669650000000000 = (5607767491189295039711 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P08U / q11EdgeS003G025082Y) = q11EdgeS003G025082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P08LogK : Int := 0
def q11EdgeS003G025082P08LogDown : Rat := ((363328833755 : Rat) / 274877906944)
def q11EdgeS003G025082P08LogUp : Rat := ((1453315335021 : Rat) / 1099511627776)
def q11EdgeS003G025082P08LogY : Rat := ((88450926811 : Rat) / 638206740699)
theorem q11EdgeS003G025082P08LogK_exact : logRed q11EdgeS003G025082P08LogArgument = q11EdgeS003G025082P08LogK := by
  have hBridge1 : q11EdgeS003G025082P08LogArgument = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8278281699968268515319582818767897065578881 : Int) * 34709778344417518651956132282261189066963521 + (-10942088685794625069302352123485914792166431 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P08LogArgument.num = (34709778344417518651956132282261189066963521 : Int) ∧ q11EdgeS003G025082P08LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (8278281699968268515319582818767897065578881) (-10942088685794625069302352123485914792166431) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34709778344417518651956132282261189066963521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34709778344417518651956132282261189066963521 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34709778344417518651956132282261189066963521 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26259823981464991623302801929116738025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26259823981464991623302801929116738025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26259823981464991623302801929116738025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34709778344417518651956132282261189066963521 : Int) * 1 * (26259823981464991623302801929116738025000000 : Int) = (34709778344417518651956132282261189066963521 : Int) * 26259823981464991623302801929116738025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P08LogArgument / pow2z (0 : Int)) = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (34709778344417518651956132282261189066963521 : Int) * 3 ≤ (4 : Int) * 26259823981464991623302801929116738025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909960892607410537342810869683384899109437 rfl
  have hBridge42 : (q11EdgeS003G025082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt45 : (2 : Int) * 26259823981464991623302801929116738025000000 ≤ (34709778344417518651956132282261189066963521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51609687070322572709262792988550091150890563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34709778344417518651956132282261189066963521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G025082P08LogDown_exact : rdn (q11EdgeS003G025082P08LogArgument / pow2z q11EdgeS003G025082P08LogK) = q11EdgeS003G025082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogArgument = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34709778344417518651956132282261189066963521 : Int) * 1 * (26259823981464991623302801929116738025000000 : Int) = (34709778344417518651956132282261189066963521 : Int) * 26259823981464991623302801929116738025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P08LogArgument / pow2z q11EdgeS003G025082P08LogK) = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26259823981464991623302801929116738025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1453315335020 : Int) * 26259823981464991623302801929116738025000000 ≤ (34709778344417518651956132282261189066963521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25635724161322987695187465513907504822359296 rfl
  have hInt18 : (34709778344417518651956132282261189066963521 : Int) * 1099511627776 < ((1453315335020 : Int)+1) * 26259823981464991623302801929116738025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624099820142003928115336415209233202640703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P08LogArgument / pow2z q11EdgeS003G025082P08LogK)) = N3.frac (1453315335020) 1099511627776 := root129_rdn_cert (1453315335020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P08LogDown = N3.frac (363328833755) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1453315335020 : Int) * 274877906944 = (363328833755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P08LogArgument / pow2z q11EdgeS003G025082P08LogK)) = q11EdgeS003G025082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P08LogUp_exact : rup (q11EdgeS003G025082P08LogArgument / pow2z q11EdgeS003G025082P08LogK) = q11EdgeS003G025082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogArgument = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34709778344417518651956132282261189066963521 : Int) * 1 * (26259823981464991623302801929116738025000000 : Int) = (34709778344417518651956132282261189066963521 : Int) * 26259823981464991623302801929116738025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P08LogArgument / pow2z q11EdgeS003G025082P08LogK) = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (26259823981464991623302801929116738025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1453315335021 : Int)-1) * 26259823981464991623302801929116738025000000 < (34709778344417518651956132282261189066963521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25635724161322987695187465513907504822359295 rfl
  have hInt18 : (34709778344417518651956132282261189066963521 : Int) * 1099511627776 ≤ (1453315335021 : Int) * 26259823981464991623302801929116738025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 624099820142003928115336415209233202640704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P08LogArgument / pow2z q11EdgeS003G025082P08LogK)) = N3.frac (1453315335021) 1099511627776 := root129_rup_cert (1453315335021 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P08LogUp = N3.frac (1453315335021) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1453315335021 : Int) * 1099511627776 = (1453315335021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P08LogArgument / pow2z q11EdgeS003G025082P08LogK)) = q11EdgeS003G025082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P08LogY_exact : logCoordinate q11EdgeS003G025082P08LogDown = q11EdgeS003G025082P08LogY := by
  have hBridge1 : q11EdgeS003G025082P08LogDown = N3.frac (363328833755) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((363328833755 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (88450926811 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P08LogDown - (1 : Rat)) = N3.frac (88450926811) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((363328833755 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (638206740699 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P08LogDown + (1 : Rat)) = N3.frac (638206740699) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88450926811 : Int) * 274877906944 * (638206740699 : Int) = (88450926811 : Int) * 274877906944 * (638206740699 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P08LogDown - (1 : Rat)) / (q11EdgeS003G025082P08LogDown + (1 : Rat))) = N3.frac (88450926811) (638206740699) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P08LogDown = ((q11EdgeS003G025082P08LogDown - (1 : Rat)) / (q11EdgeS003G025082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P08LogDown = N3.frac (88450926811) (638206740699) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt23 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88450926811 : Int) * 638206740699 = (88450926811 : Int) * 638206740699 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P08LogDown = q11EdgeS003G025082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P08LogH0 : Rat := ((160884756213989456770907356715830916198717656706541900765745826286436971337480529699183907227096896315786145840958112196 : Rat) / 159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755)
def q11EdgeS003G025082P08LogH1 : Rat := ((132346436441329327389509264978335129744556999812607056917512957714497929319105928730471862646321 : Rat) / 392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755)
def q11EdgeS003G025082P08LogH2 : Rat := ((195390065673843584696521647724339757778915641891103897596184621161309216 : Rat) / 963530100726830329919270672225565671620890576465520079152442177946619755)
def q11EdgeS003G025082P08LogH3 : Rat := ((68614372852923557823419391077232578529328273093 : Rat) / 473121308719871792587064651030850819065290305351)
def q11EdgeS003G025082P08LogH4 : Rat := ((56182696057945318034100 : Rat) / 497820698067782983677179)
def q11EdgeS003G025082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P08LogP1 : Rat := ((7823566453724878629721 : Rat) / 407307843873640623008601)
def q11EdgeS003G025082P08LogP2 : Rat := ((61208192055849273469489097727052194624537841 : Rat) / 165899679680994005192866825686142494996919977201)
def q11EdgeS003G025082P08LogP3 : Rat := ((478866358061291988725461643282080757106895433988728765266991772361 : Rat) / 67572240830193295864468332857377332814971546920958551005495944946905801)
def q11EdgeS003G025082P08LogP4 : Rat := ((3746442774745730110281131018238127444583808056618402942569129735196005460193822840941281 : Rat) / 27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401)
def q11EdgeS003G025082P08LogP5 : Rat := ((29310544013300646000673272939721821507567020540457736031145956939685186719741575279551493286456440109102412601 : Rat) / 11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001)
def q11EdgeS003G025082P08LogP6 : Rat := ((229312988882885506834834465856292474830629010954814401159540536396274581445399569981001459709850578048323170400589934838468043514321 : Rat) / 4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601)
theorem q11EdgeS003G025082P08LogH6_exact : hsum (q11EdgeS003G025082P08LogY ^ 2) 6 0 = q11EdgeS003G025082P08LogH6 := by
  have hBridge1 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt2 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge6 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge8 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P08LogH5_exact : hsum (q11EdgeS003G025082P08LogY ^ 2) 5 1 = q11EdgeS003G025082P08LogH5 := by
  have hBridge1 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt2 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge6 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge8 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823566453724878629721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 407307843873640623008601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH6)) = q11EdgeS003G025082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 5 0 q11EdgeS003G025082P08LogH6 q11EdgeS003G025082P08LogH5 q11EdgeS003G025082P08LogH6_exact hBridge32
theorem q11EdgeS003G025082P08LogH4_exact : hsum (q11EdgeS003G025082P08LogY ^ 2) 4 2 = q11EdgeS003G025082P08LogH4 := by
  have hBridge1 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt2 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge6 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge8 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogH4 = N3.frac (56182696057945318034100) (497820698067782983677179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4480386282610046853094611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823566453724878629721 : Int) * (1 : Int) * (4480386282610046853094611 : Int) = (7823566453724878629721 : Int) * 407307843873640623008601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH5) = N3.frac (7823566453724878629721) (4480386282610046853094611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4480386282610046853094611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (497820698067782983677179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4480386282610046853094611 + (7823566453724878629721 : Int) * 9) * (497820698067782983677179 : Int) = (56182696057945318034100 : Int) * 9 * 4480386282610046853094611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH5)) = N3.frac (56182696057945318034100) (497820698067782983677179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (497820698067782983677179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497820698067782983677179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56182696057945318034100 : Int) * 497820698067782983677179 = (56182696057945318034100 : Int) * 497820698067782983677179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH5)) = q11EdgeS003G025082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 4 1 q11EdgeS003G025082P08LogH5 q11EdgeS003G025082P08LogH4 q11EdgeS003G025082P08LogH5_exact hBridge32
theorem q11EdgeS003G025082P08LogH3_exact : hsum (q11EdgeS003G025082P08LogY ^ 2) 3 3 = q11EdgeS003G025082P08LogH3 := by
  have hBridge1 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt2 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge6 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge8 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogH3 = N3.frac (68614372852923557823419391077232578529328273093) (473121308719871792587064651030850819065290305351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P08LogH4 = N3.frac (56182696057945318034100) (497820698067782983677179) := rfl
  have hInt19 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (497820698067782983677179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67588758388553113226723521575835831295041472193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823566453724878629721 : Int) * (56182696057945318034100 : Int) * (67588758388553113226723521575835831295041472193 : Int) = (146516352052920656670838500199535319183828700 : Int) * 407307843873640623008601 * 497820698067782983677179 := rfl
  have hBridge23 : ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH4) = N3.frac (146516352052920656670838500199535319183828700) (67588758388553113226723521575835831295041472193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67588758388553113226723521575835831295041472193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473121308719871792587064651030850819065290305351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67588758388553113226723521575835831295041472193 + (146516352052920656670838500199535319183828700 : Int) * 7) * (473121308719871792587064651030850819065290305351 : Int) = (68614372852923557823419391077232578529328273093 : Int) * 7 * 67588758388553113226723521575835831295041472193 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH4)) = N3.frac (68614372852923557823419391077232578529328273093) (473121308719871792587064651030850819065290305351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473121308719871792587064651030850819065290305351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473121308719871792587064651030850819065290305351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68614372852923557823419391077232578529328273093 : Int) * 473121308719871792587064651030850819065290305351 = (68614372852923557823419391077232578529328273093 : Int) * 473121308719871792587064651030850819065290305351 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH4)) = q11EdgeS003G025082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 3 2 q11EdgeS003G025082P08LogH4 q11EdgeS003G025082P08LogH3 q11EdgeS003G025082P08LogH4_exact hBridge32
theorem q11EdgeS003G025082P08LogH2_exact : hsum (q11EdgeS003G025082P08LogY ^ 2) 2 4 = q11EdgeS003G025082P08LogH2 := by
  have hBridge1 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt2 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge6 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge8 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogH2 = N3.frac (195390065673843584696521647724339757778915641891103897596184621161309216) (963530100726830329919270672225565671620890576465520079152442177946619755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P08LogH3 = N3.frac (68614372852923557823419391077232578529328273093) (473121308719871792587064651030850819065290305351) := rfl
  have hInt19 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473121308719871792587064651030850819065290305351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192706020145366065983854134445113134324178115293104015830488435589323951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823566453724878629721 : Int) * (68614372852923557823419391077232578529328273093 : Int) * (192706020145366065983854134445113134324178115293104015830488435589323951 : Int) = (536809105695503742533502655845324690947505319599976353139237114397053 : Int) * 407307843873640623008601 * 473121308719871792587064651030850819065290305351 := rfl
  have hBridge23 : ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH3) = N3.frac (536809105695503742533502655845324690947505319599976353139237114397053) (192706020145366065983854134445113134324178115293104015830488435589323951) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192706020145366065983854134445113134324178115293104015830488435589323951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (963530100726830329919270672225565671620890576465520079152442177946619755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192706020145366065983854134445113134324178115293104015830488435589323951 + (536809105695503742533502655845324690947505319599976353139237114397053 : Int) * 5) * (963530100726830329919270672225565671620890576465520079152442177946619755 : Int) = (195390065673843584696521647724339757778915641891103897596184621161309216 : Int) * 5 * 192706020145366065983854134445113134324178115293104015830488435589323951 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH3)) = N3.frac (195390065673843584696521647724339757778915641891103897596184621161309216) (963530100726830329919270672225565671620890576465520079152442177946619755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (963530100726830329919270672225565671620890576465520079152442177946619755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (963530100726830329919270672225565671620890576465520079152442177946619755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195390065673843584696521647724339757778915641891103897596184621161309216 : Int) * 963530100726830329919270672225565671620890576465520079152442177946619755 = (195390065673843584696521647724339757778915641891103897596184621161309216 : Int) * 963530100726830329919270672225565671620890576465520079152442177946619755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH3)) = q11EdgeS003G025082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 2 3 q11EdgeS003G025082P08LogH3 q11EdgeS003G025082P08LogH2 q11EdgeS003G025082P08LogH3_exact hBridge32
theorem q11EdgeS003G025082P08LogH1_exact : hsum (q11EdgeS003G025082P08LogY ^ 2) 1 5 = q11EdgeS003G025082P08LogH1 := by
  have hBridge1 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt2 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge6 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge8 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogH1 = N3.frac (132346436441329327389509264978335129744556999812607056917512957714497929319105928730471862646321) (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P08LogH2 = N3.frac (195390065673843584696521647724339757778915641891103897596184621161309216) (963530100726830329919270672225565671620890576465520079152442177946619755) := rfl
  have hInt19 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (963530100726830329919270672225565671620890576465520079152442177946619755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823566453724878629721 : Int) * (195390065673843584696521647724339757778915641891103897596184621161309216 : Int) * (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 : Int) = (1528647163196983591867722885110529538170702688174423353330333881301697297842474172196448808736 : Int) * 407307843873640623008601 * 963530100726830329919270672225565671620890576465520079152442177946619755 := rfl
  have hBridge23 : ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH2) = N3.frac (1528647163196983591867722885110529538170702688174423353330333881301697297842474172196448808736) (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 + (1528647163196983591867722885110529538170702688174423353330333881301697297842474172196448808736 : Int) * 3) * (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 : Int) = (132346436441329327389509264978335129744556999812607056917512957714497929319105928730471862646321 : Int) * 3 * 392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH2)) = N3.frac (132346436441329327389509264978335129744556999812607056917512957714497929319105928730471862646321) (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132346436441329327389509264978335129744556999812607056917512957714497929319105928730471862646321 : Int) * 392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 = (132346436441329327389509264978335129744556999812607056917512957714497929319105928730471862646321 : Int) * 392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH2)) = q11EdgeS003G025082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 1 4 q11EdgeS003G025082P08LogH2 q11EdgeS003G025082P08LogH1 q11EdgeS003G025082P08LogH2_exact hBridge32
theorem q11EdgeS003G025082P08LogH0_exact : hsum (q11EdgeS003G025082P08LogY ^ 2) 0 6 = q11EdgeS003G025082P08LogH0 := by
  have hBridge1 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt2 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge6 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge8 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P08LogH0 = N3.frac (160884756213989456770907356715830916198717656706541900765745826286436971337480529699183907227096896315786145840958112196) (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P08LogH1 = N3.frac (132346436441329327389509264978335129744556999812607056917512957714497929319105928730471862646321) (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755) := rfl
  have hInt19 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7823566453724878629721 : Int) * (132346436441329327389509264978335129744556999812607056917512957714497929319105928730471862646321 : Int) * (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 : Int) = (1035421140412415931985666972066988562889048066681391083753257421366934998474269350909453959623172308402224691341906441 : Int) * 407307843873640623008601 * 392453367834397031392924626279673800619158891373297900692547871499588696063790363674826241512755 := rfl
  have hBridge23 : ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH1) = N3.frac (1035421140412415931985666972066988562889048066681391083753257421366934998474269350909453959623172308402224691341906441) (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 + (1035421140412415931985666972066988562889048066681391083753257421366934998474269350909453959623172308402224691341906441 : Int) * 1) * (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 : Int) = (160884756213989456770907356715830916198717656706541900765745826286436971337480529699183907227096896315786145840958112196 : Int) * 1 * 159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH1)) = N3.frac (160884756213989456770907356715830916198717656706541900765745826286436971337480529699183907227096896315786145840958112196) (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160884756213989456770907356715830916198717656706541900765745826286436971337480529699183907227096896315786145840958112196 : Int) * 159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 = (160884756213989456770907356715830916198717656706541900765745826286436971337480529699183907227096896315786145840958112196 : Int) * 159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P08LogY ^ 2) * q11EdgeS003G025082P08LogH1)) = q11EdgeS003G025082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 0 5 q11EdgeS003G025082P08LogH1 q11EdgeS003G025082P08LogH0 q11EdgeS003G025082P08LogH1_exact hBridge32
theorem q11EdgeS003G025082P08LogP0_exact : (q11EdgeS003G025082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P08LogP0 := by
  have hBridge1 : q11EdgeS003G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P08LogP1_exact : (q11EdgeS003G025082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P08LogP1 := by
  have hBridge1 : q11EdgeS003G025082P08LogP1 = N3.frac (7823566453724878629721) (407307843873640623008601) := rfl
  have hBridge2 : q11EdgeS003G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt4 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge8 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge10 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7823566453724878629721 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 1 * 407307843873640623008601 := rfl
  have hBridge15 : (q11EdgeS003G025082P08LogP0 * (q11EdgeS003G025082P08LogY ^ 2)) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7823566453724878629721 : Int) * 407307843873640623008601 = (7823566453724878629721 : Int) * 407307843873640623008601 := rfl
  have hBridge19 : (q11EdgeS003G025082P08LogP0 * (q11EdgeS003G025082P08LogY ^ 2)) = q11EdgeS003G025082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 0 q11EdgeS003G025082P08LogP0 q11EdgeS003G025082P08LogP1 q11EdgeS003G025082P08LogP0_exact hBridge19
theorem q11EdgeS003G025082P08LogP2_exact : (q11EdgeS003G025082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P08LogP2 := by
  have hBridge1 : q11EdgeS003G025082P08LogP2 = N3.frac (61208192055849273469489097727052194624537841) (165899679680994005192866825686142494996919977201) := rfl
  have hBridge2 : q11EdgeS003G025082P08LogP1 = N3.frac (7823566453724878629721) (407307843873640623008601) := rfl
  have hBridge3 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt4 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge8 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge10 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge9.trans hBridge8
  have hInt11 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165899679680994005192866825686142494996919977201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7823566453724878629721 : Int) * (7823566453724878629721 : Int) * (165899679680994005192866825686142494996919977201 : Int) = (61208192055849273469489097727052194624537841 : Int) * 407307843873640623008601 * 407307843873640623008601 := rfl
  have hBridge15 : (q11EdgeS003G025082P08LogP1 * (q11EdgeS003G025082P08LogY ^ 2)) = N3.frac (61208192055849273469489097727052194624537841) (165899679680994005192866825686142494996919977201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165899679680994005192866825686142494996919977201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165899679680994005192866825686142494996919977201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61208192055849273469489097727052194624537841 : Int) * 165899679680994005192866825686142494996919977201 = (61208192055849273469489097727052194624537841 : Int) * 165899679680994005192866825686142494996919977201 := rfl
  have hBridge19 : (q11EdgeS003G025082P08LogP1 * (q11EdgeS003G025082P08LogY ^ 2)) = q11EdgeS003G025082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 1 q11EdgeS003G025082P08LogP1 q11EdgeS003G025082P08LogP2 q11EdgeS003G025082P08LogP1_exact hBridge19
theorem q11EdgeS003G025082P08LogP3_exact : (q11EdgeS003G025082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P08LogP3 := by
  have hBridge1 : q11EdgeS003G025082P08LogP3 = N3.frac (478866358061291988725461643282080757106895433988728765266991772361) (67572240830193295864468332857377332814971546920958551005495944946905801) := rfl
  have hBridge2 : q11EdgeS003G025082P08LogP2 = N3.frac (61208192055849273469489097727052194624537841) (165899679680994005192866825686142494996919977201) := rfl
  have hBridge3 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt4 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge8 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge10 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge9.trans hBridge8
  have hInt11 : (165899679680994005192866825686142494996919977201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (67572240830193295864468332857377332814971546920958551005495944946905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61208192055849273469489097727052194624537841 : Int) * (7823566453724878629721 : Int) * (67572240830193295864468332857377332814971546920958551005495944946905801 : Int) = (478866358061291988725461643282080757106895433988728765266991772361 : Int) * 165899679680994005192866825686142494996919977201 * 407307843873640623008601 := rfl
  have hBridge15 : (q11EdgeS003G025082P08LogP2 * (q11EdgeS003G025082P08LogY ^ 2)) = N3.frac (478866358061291988725461643282080757106895433988728765266991772361) (67572240830193295864468332857377332814971546920958551005495944946905801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (67572240830193295864468332857377332814971546920958551005495944946905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (67572240830193295864468332857377332814971546920958551005495944946905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478866358061291988725461643282080757106895433988728765266991772361 : Int) * 67572240830193295864468332857377332814971546920958551005495944946905801 = (478866358061291988725461643282080757106895433988728765266991772361 : Int) * 67572240830193295864468332857377332814971546920958551005495944946905801 := rfl
  have hBridge19 : (q11EdgeS003G025082P08LogP2 * (q11EdgeS003G025082P08LogY ^ 2)) = q11EdgeS003G025082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 2 q11EdgeS003G025082P08LogP2 q11EdgeS003G025082P08LogP3 q11EdgeS003G025082P08LogP2_exact hBridge19
theorem q11EdgeS003G025082P08LogP4_exact : (q11EdgeS003G025082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P08LogP4 := by
  have hBridge1 : q11EdgeS003G025082P08LogP4 = N3.frac (3746442774745730110281131018238127444583808056618402942569129735196005460193822840941281) (27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401) := rfl
  have hBridge2 : q11EdgeS003G025082P08LogP3 = N3.frac (478866358061291988725461643282080757106895433988728765266991772361) (67572240830193295864468332857377332814971546920958551005495944946905801) := rfl
  have hBridge3 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt4 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge8 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge10 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge9.trans hBridge8
  have hInt11 : (67572240830193295864468332857377332814971546920958551005495944946905801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (478866358061291988725461643282080757106895433988728765266991772361 : Int) * (7823566453724878629721 : Int) * (27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401 : Int) = (3746442774745730110281131018238127444583808056618402942569129735196005460193822840941281 : Int) * 67572240830193295864468332857377332814971546920958551005495944946905801 * 407307843873640623008601 := rfl
  have hBridge15 : (q11EdgeS003G025082P08LogP3 * (q11EdgeS003G025082P08LogY ^ 2)) = N3.frac (3746442774745730110281131018238127444583808056618402942569129735196005460193822840941281) (27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3746442774745730110281131018238127444583808056618402942569129735196005460193822840941281 : Int) * 27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401 = (3746442774745730110281131018238127444583808056618402942569129735196005460193822840941281 : Int) * 27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401 := rfl
  have hBridge19 : (q11EdgeS003G025082P08LogP3 * (q11EdgeS003G025082P08LogY ^ 2)) = q11EdgeS003G025082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 3 q11EdgeS003G025082P08LogP3 q11EdgeS003G025082P08LogP4 q11EdgeS003G025082P08LogP3_exact hBridge19
theorem q11EdgeS003G025082P08LogP5_exact : (q11EdgeS003G025082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P08LogP5 := by
  have hBridge1 : q11EdgeS003G025082P08LogP5 = N3.frac (29310544013300646000673272939721821507567020540457736031145956939685186719741575279551493286456440109102412601) (11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001) := rfl
  have hBridge2 : q11EdgeS003G025082P08LogP4 = N3.frac (3746442774745730110281131018238127444583808056618402942569129735196005460193822840941281) (27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401) := rfl
  have hBridge3 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt4 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge8 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge10 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge9.trans hBridge8
  have hInt11 : (27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3746442774745730110281131018238127444583808056618402942569129735196005460193822840941281 : Int) * (7823566453724878629721 : Int) * (11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001 : Int) = (29310544013300646000673272939721821507567020540457736031145956939685186719741575279551493286456440109102412601 : Int) * 27522703718256415188594714050782318484979974200205307321295565014256869594083999530442359794401 * 407307843873640623008601 := rfl
  have hBridge15 : (q11EdgeS003G025082P08LogP4 * (q11EdgeS003G025082P08LogY ^ 2)) = N3.frac (29310544013300646000673272939721821507567020540457736031145956939685186719741575279551493286456440109102412601) (11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29310544013300646000673272939721821507567020540457736031145956939685186719741575279551493286456440109102412601 : Int) * 11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001 = (29310544013300646000673272939721821507567020540457736031145956939685186719741575279551493286456440109102412601 : Int) * 11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001 := rfl
  have hBridge19 : (q11EdgeS003G025082P08LogP4 * (q11EdgeS003G025082P08LogY ^ 2)) = q11EdgeS003G025082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 4 q11EdgeS003G025082P08LogP4 q11EdgeS003G025082P08LogP5 q11EdgeS003G025082P08LogP4_exact hBridge19
theorem q11EdgeS003G025082P08LogP6_exact : (q11EdgeS003G025082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P08LogP6 := by
  have hBridge1 : q11EdgeS003G025082P08LogP6 = N3.frac (229312988882885506834834465856292474830629010954814401159540536396274581445399569981001459709850578048323170400589934838468043514321) (4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601) := rfl
  have hBridge2 : q11EdgeS003G025082P08LogP5 = N3.frac (29310544013300646000673272939721821507567020540457736031145956939685186719741575279551493286456440109102412601) (11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001) := rfl
  have hBridge3 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hInt4 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge8 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge10 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge9.trans hBridge8
  have hInt11 : (11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29310544013300646000673272939721821507567020540457736031145956939685186719741575279551493286456440109102412601 : Int) * (7823566453724878629721 : Int) * (4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601 : Int) = (229312988882885506834834465856292474830629010954814401159540536396274581445399569981001459709850578048323170400589934838468043514321 : Int) * 11210213109056052214677624995017210509525642683834373406269608725602314236761477998450416203173481943374976288414643001 * 407307843873640623008601 := rfl
  have hBridge15 : (q11EdgeS003G025082P08LogP5 * (q11EdgeS003G025082P08LogY ^ 2)) = N3.frac (229312988882885506834834465856292474830629010954814401159540536396274581445399569981001459709850578048323170400589934838468043514321) (4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229312988882885506834834465856292474830629010954814401159540536396274581445399569981001459709850578048323170400589934838468043514321 : Int) * 4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601 = (229312988882885506834834465856292474830629010954814401159540536396274581445399569981001459709850578048323170400589934838468043514321 : Int) * 4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601 := rfl
  have hBridge19 : (q11EdgeS003G025082P08LogP5 * (q11EdgeS003G025082P08LogY ^ 2)) = q11EdgeS003G025082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08LogY ^ 2) 5 q11EdgeS003G025082P08LogP5 q11EdgeS003G025082P08LogP6 q11EdgeS003G025082P08LogP5_exact hBridge19
def q11EdgeS003G025082P08LogPositive : QI := ⟨((76685789765 : Rat) / 274877906944), ((306743159093 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P08LogPositive_exact : logPos q11EdgeS003G025082P08LogArgument q11EdgeS003G025082P08LogK = q11EdgeS003G025082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P08LogArgument q11EdgeS003G025082P08LogK q11EdgeS003G025082P08LogDown q11EdgeS003G025082P08LogUp q11EdgeS003G025082P08LogY q11EdgeS003G025082P08LogH0 q11EdgeS003G025082P08LogP6 q11EdgeS003G025082P08LogPositive
    q11EdgeS003G025082P08LogDown_exact q11EdgeS003G025082P08LogUp_exact q11EdgeS003G025082P08LogY_exact q11EdgeS003G025082P08LogH0_exact q11EdgeS003G025082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P08LogDown = N3.frac (363328833755) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G025082P08LogUp = N3.frac (1453315335021) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P08LogY = N3.frac (88450926811) (638206740699) := rfl
  have hBridge7 : q11EdgeS003G025082P08LogH0 = N3.frac (160884756213989456770907356715830916198717656706541900765745826286436971337480529699183907227096896315786145840958112196) (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755) := rfl
  have hBridge8 : q11EdgeS003G025082P08LogP6 = N3.frac (229312988882885506834834465856292474830629010954814401159540536396274581445399569981001459709850578048323170400589934838468043514321) (4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (363328833755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 363328833754 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (638206740699 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638206740698 rfl
  have hInt15 : (0 : Int) * 638206740699 ≤ (88450926811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88450926811 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G025082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88450926811 : Int) * (160884756213989456770907356715830916198717656706541900765745826286436971337480529699183907227096896315786145840958112196 : Int) * (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 : Int) = (14230405796889158895169175002933429693743849785403760969535808936690356473735995113560027624572961532032855929706358027965122486956 : Int) * 638206740699 * 159849335073577040838921689743763927635828608639860509681992568865070036339006260348274453267473724007383921149616205755 := rfl
  have hBridge21 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0) = N3.frac (14230405796889158895169175002933429693743849785403760969535808936690356473735995113560027624572961532032855929706358027965122486956) (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14230405796889158895169175002933429693743849785403760969535808936690356473735995113560027624572961532032855929706358027965122486956 : Int) * (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 : Int) = (28460811593778317790338350005866859387487699570807521939071617873380712947471990227120055249145923064065711859412716055930244973912 : Int) * 1 * 102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) = N3.frac (28460811593778317790338350005866859387487699570807521939071617873380712947471990227120055249145923064065711859412716055930244973912) (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2914056911889011385579379969266704992033098841445787834288855209376323839109284749686549458408965120056088355159199211565857764360859801298798275239409099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88450926811 : Int) * (229312988882885506834834465856292474830629010954814401159540536396274581445399569981001459709850578048323170400589934838468043514321 : Int) * (2914056911889011385579379969266704992033098841445787834288855209376323839109284749686549458408965120056088355159199211565857764360859801298798275239409099 : Int) = (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331 : Int) * 638206740699 * 4566007730813641958310631818785826910417470412587582537737121070670730006252275673735769011884240803769957104063174255768121407772883967451601 := rfl
  have hBridge31 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) = N3.frac (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331) (2914056911889011385579379969266704992033098841445787834288855209376323839109284749686549458408965120056088355159199211565857764360859801298798275239409099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (638206740699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88450926811 : Int) * (88450926811 : Int) * (407307843873640623008601 : Int) = (7823566453724878629721 : Int) * 638206740699 * 638206740699 := rfl
  have hBridge36 : (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) = N3.frac (7823566453724878629721) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G025082P08LogY ^ 2) = (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogY) := pow_two q11EdgeS003G025082P08LogY
  have hBridge38 : (q11EdgeS003G025082P08LogY ^ 2) = N3.frac (7823566453724878629721) (407307843873640623008601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 407307843873640623008601 - (7823566453724878629721 : Int) * 1) * (407307843873640623008601 : Int) = (399484277419915744378880 : Int) * 1 * 407307843873640623008601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2)) = N3.frac (399484277419915744378880) (407307843873640623008601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2914056911889011385579379969266704992033098841445787834288855209376323839109284749686549458408965120056088355159199211565857764360859801298798275239409099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (407307843873640623008601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2858083725408535156674077143638391794816029267584646927957457329191751173313334731994957889485503853720029620026123389774002385152368524302160382520197120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (399484277419915744378880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331 : Int) * 407307843873640623008601 * (2858083725408535156674077143638391794816029267584646927957457329191751173313334731994957889485503853720029620026123389774002385152368524302160382520197120 : Int) = (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331 : Int) * 2914056911889011385579379969266704992033098841445787834288855209376323839109284749686549458408965120056088355159199211565857764360859801298798275239409099 * (399484277419915744378880 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))) = N3.frac (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331) (2858083725408535156674077143638391794816029267584646927957457329191751173313334731994957889485503853720029620026123389774002385152368524302160382520197120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2858083725408535156674077143638391794816029267584646927957457329191751173313334731994957889485503853720029620026123389774002385152368524302160382520197120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331 : Int) * (1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560 : Int) = (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331 : Int) * 1 * 2858083725408535156674077143638391794816029267584646927957457329191751173313334731994957889485503853720029620026123389774002385152368524302160382520197120 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2)))) = N3.frac (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331) (1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G025082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G025082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G025082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G025082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1453315335021 : Int) * 274877906944 - (363328833755 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G025082P08LogUp - q11EdgeS003G025082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1453315335020 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (363328833755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1453315335020 : Int) = (1 : Int) * 1099511627776 * (363328833755 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G025082P08LogUp - q11EdgeS003G025082P08LogDown) / q11EdgeS003G025082P08LogDown) = N3.frac (1) (1453315335020) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28460811593778317790338350005866859387487699570807521939071617873380712947471990227120055249145923064065711859412716055930244973912 : Int) * 1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560 - (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331 : Int) * 102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745) * (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) = (6139609247023084233554165064583186157427876135842368091833959931056539367354320484560944093637157567013709547137039401008944730525878695683966836550691325 : Int) * 102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 * 1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) = N3.frac (6139609247023084233554165064583186157427876135842368091833959931056539367354320484560944093637157567013709547137039401008944730525878695683966836550691325) (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G025082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6139609247023084233554165064583186157427876135842368091833959931056539367354320484560944093637157567013709547137039401008944730525878695683966836550691325 : Int) * 1 + (0 : Int) * 22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824) * (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) = (6139609247023084233554165064583186157427876135842368091833959931056539367354320484560944093637157567013709547137039401008944730525878695683966836550691325 : Int) * 22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) + ((q11EdgeS003G025082P08LogK : Rat) * L2.lo)) = N3.frac (6139609247023084233554165064583186157427876135842368091833959931056539367354320484560944093637157567013709547137039401008944730525878695683966836550691325) (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (110036223428228603531951970030078084100417126802008906726362107173882420172563387181805878745191898368221140371005750506299091828366188185633174727027589120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28460811593778317790338350005866859387487699570807521939071617873380712947471990227120055249145923064065711859412716055930244973912 : Int) * 1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560 + (20282946396491762615540583604755204135054026269057605825051313519174564696486695957040432773280158774698275966378061877620596024247570001360331 : Int) * 102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745) * (110036223428228603531951970030078084100417126802008906726362107173882420172563387181805878745191898368221140371005750506299091828366188185633174727027589120 : Int) = (30698046238238994912830556765709180662271682116010160504604670952340599118724485386063671645570014482153692186988731503866945181782965266153959962962947599 : Int) * 102016923140209948589085428273065272716949068936225407378145410347314653400282675657428879428560596268376361326474971809649516522745 * 1429041862704267578337038571819195897408014633792323463978728664595875586656667365997478944742751926860014810013061694887001192576184262151080191260098560 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) = N3.frac (30698046238238994912830556765709180662271682116010160504604670952340599118724485386063671645570014482153692186988731503866945181782965266153959962962947599) (110036223428228603531951970030078084100417126802008906726362107173882420172563387181805878745191898368221140371005750506299091828366188185633174727027589120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (110036223428228603531951970030078084100417126802008906726362107173882420172563387181805878745191898368221140371005750506299091828366188185633174727027589120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1453315335020 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((30698046238238994912830556765709180662271682116010160504604670952340599118724485386063671645570014482153692186988731503866945181782965266153959962962947599 : Int) * 1453315335020 + (1 : Int) * 110036223428228603531951970030078084100417126802008906726362107173882420172563387181805878745191898368221140371005750506299091828366188185633174727027589120) * (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) = (6139609247662941769651161181618798702615667835436016955361159363112064930112261997302265606945438253983343958155285212766669814517097499296148585500087811 : Int) * 110036223428228603531951970030078084100417126802008906726362107173882420172563387181805878745191898368221140371005750506299091828366188185633174727027589120 * 1453315335020 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) + ((q11EdgeS003G025082P08LogUp - q11EdgeS003G025082P08LogDown) / q11EdgeS003G025082P08LogDown)) = N3.frac (6139609247662941769651161181618798702615667835436016955361159363112064930112261997302265606945438253983343958155285212766669814517097499296148585500087811) (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G025082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6139609247662941769651161181618798702615667835436016955361159363112064930112261997302265606945438253983343958155285212766669814517097499296148585500087811 : Int) * 1 + (0 : Int) * 22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824) * (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Int) = (6139609247662941769651161181618798702615667835436016955361159363112064930112261997302265606945438253983343958155285212766669814517097499296148585500087811 : Int) * 22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) + ((q11EdgeS003G025082P08LogUp - q11EdgeS003G025082P08LogDown) / q11EdgeS003G025082P08LogDown)) + ((q11EdgeS003G025082P08LogK : Rat) * L2.hi)) = N3.frac (6139609247662941769651161181618798702615667835436016955361159363112064930112261997302265606945438253983343958155285212766669814517097499296148585500087811) (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (306743159060 : Int) * 22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 ≤ (6139609247023084233554165064583186157427876135842368091833959931056539367354320484560944093637157567013709547137039401008944730525878695683966836550691325 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21568022434457200981132231827093135643185596898681189712939877543101406077775556674429742547717245465117124399117266068111384673884177699572781799975157760 rfl
  have hInt114 : (6139609247023084233554165064583186157427876135842368091833959931056539367354320484560944093637157567013709547137039401008944730525878695683966836550691325 : Int) * 1099511627776 < ((306743159060 : Int)+1) * 22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439222251188519725258162178922481176897828461720591632332543891675077956737120761931433201321134208527103675083884033148433691789059937553853145430360063 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) + ((q11EdgeS003G025082P08LogK : Rat) * L2.lo))) = N3.frac (306743159060) 1099511627776 := root129_rdn_cert (306743159060 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((306743159093 : Int)-1) * 22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 < (6139609247662941769651161181618798702615667835436016955361159363112064930112261997302265606945438253983343958155285212766669814517097499296148585500087811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20866993552543016842417376955268604623550445053987711054176016753416633518584139825827463608375339850796308146511249669688502622149796721629971721672982527 rfl
  have hInt118 : (6139609247662941769651161181618798702615667835436016955361159363112064930112261997302265606945438253983343958155285212766669814517097499296148585500087811 : Int) * 1099511627776 ≤ (306743159093 : Int) * 22007244685645720706390394006015616820083425360401781345272421434776484034512677436361175749038379673644228074201150101259818365673237637126634945405517824 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1140251133102703863973017050747012196532980306414070291096404681359850515928537610533712140663039822847919927689900431571315743523440915496663223732535296 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) + ((q11EdgeS003G025082P08LogUp - q11EdgeS003G025082P08LogDown) / q11EdgeS003G025082P08LogDown)) + ((q11EdgeS003G025082P08LogK : Rat) * L2.hi))) = N3.frac (306743159093) 1099511627776 := root129_rup_cert (306743159093 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G025082P08LogPositive.lo = N3.frac (76685789765) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G025082P08LogPositive.hi = N3.frac (306743159093) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (306743159060 : Int) * 274877906944 = (76685789765 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) + ((q11EdgeS003G025082P08LogK : Rat) * L2.lo))) = q11EdgeS003G025082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (306743159093 : Int) * 1099511627776 = (306743159093 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P08LogY * q11EdgeS003G025082P08LogP6) / ((1 : Rat) - (q11EdgeS003G025082P08LogY ^ 2))))) + ((q11EdgeS003G025082P08LogUp - q11EdgeS003G025082P08LogDown) / q11EdgeS003G025082P08LogDown)) + ((q11EdgeS003G025082P08LogK : Rat) * L2.hi))) = q11EdgeS003G025082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G025082P08LogValue : QI := ⟨((76685789765 : Rat) / 274877906944), ((306743159093 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P08LogValue_exact : logI q11EdgeS003G025082P08LogArgument = q11EdgeS003G025082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P08LogArgument q11EdgeS003G025082P08LogK q11EdgeS003G025082P08LogPositive q11EdgeS003G025082P08LogValue q11EdgeS003G025082P08LogK_exact q11EdgeS003G025082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P08LogArgument = N3.frac (34709778344417518651956132282261189066963521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (34709778344417518651956132282261189066963521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34709778344417518651956132282261189066963520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P08LogPositive.lo = N3.frac (76685789765) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G025082P08LogPositive.hi = N3.frac (306743159093) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082P08LogValue.lo = N3.frac (76685789765) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G025082P08LogValue.hi = N3.frac (306743159093) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (76685789765 : Int) * 274877906944 = (76685789765 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G025082P08LogPositive.lo = q11EdgeS003G025082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (306743159093 : Int) * 1099511627776 = (306743159093 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082P08LogPositive.hi = q11EdgeS003G025082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P08AtanMagnitude : Rat := ((5607767491189295039711 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082P08AtanReduced : Rat := ((1806300669650000000000 : Rat) / 5607767491189295039711)
def q11EdgeS003G025082P08AtanRatio : Rat := ((1617435187410704960289 : Rat) / 24237370634407180158844)
def q11EdgeS003G025082P08AtanDown : Rat := ((36686916715 : Rat) / 549755813888)
def q11EdgeS003G025082P08AtanUp : Rat := ((73373833431 : Rat) / 1099511627776)
def q11EdgeS003G025082P08AtanIndex : Nat := 1
theorem q11EdgeS003G025082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P08AtanArgument = q11EdgeS003G025082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P08AtanArgument = N3.frac (5607767491189295039711) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (5607767491189295039711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5607767491189295039711 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P08AtanMagnitude = N3.frac (5607767491189295039711) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5607767491189295039711 : Int) * 1806300669650000000000 = (5607767491189295039711 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082P08AtanArgument = q11EdgeS003G025082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P08AtanMagnitude = q11EdgeS003G025082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P08AtanMagnitude = N3.frac (5607767491189295039711) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (5607767491189295039711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3801466821539295039710 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (5607767491189295039711 : Int) = (1806300669650000000000 : Int) * 1 * (5607767491189295039711 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P08AtanMagnitude) = N3.frac (1806300669650000000000) (5607767491189295039711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P08AtanReduced = N3.frac (1806300669650000000000) (5607767491189295039711) := rfl
  have hInt14 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 5607767491189295039711 = (1806300669650000000000 : Int) * 5607767491189295039711 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P08AtanMagnitude) = q11EdgeS003G025082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P08AtanIndex_exact : atIdx q11EdgeS003G025082P08AtanReduced = q11EdgeS003G025082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P08AtanReduced = N3.frac (1806300669650000000000) (5607767491189295039711) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5607767491189295039711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5607767491189295039710 rfl
  have hInt12 : (1 : Int) * 5607767491189295039711 ≤ (1806300669650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8842637866010704960289 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5607767491189295039711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5607767491189295039710 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1806300669650000000000 : Int) * 8 < (3 : Int) * 5607767491189295039711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2372897116367885119132 rfl
  have hBridge25 : q11EdgeS003G025082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P08AtanIndex]
theorem q11EdgeS003G025082P08AtanRatio_exact : (q11EdgeS003G025082P08AtanReduced - (q11EdgeS003G025082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P08AtanReduced * ((q11EdgeS003G025082P08AtanIndex : Rat) / 4)) = q11EdgeS003G025082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P08AtanReduced = N3.frac (1806300669650000000000) (5607767491189295039711) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22431069964757180158844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 4 - (1 : Int) * 5607767491189295039711) * (22431069964757180158844 : Int) = (1617435187410704960289 : Int) * 5607767491189295039711 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P08AtanReduced - ((q11EdgeS003G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1617435187410704960289) (22431069964757180158844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (1 : Int) * (5607767491189295039711 : Int) = (451575167412500000000 : Int) * 5607767491189295039711 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P08AtanReduced * ((q11EdgeS003G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (451575167412500000000) (5607767491189295039711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5607767491189295039711 + (451575167412500000000 : Int) * 1) * (5607767491189295039711 : Int) = (6059342658601795039711 : Int) * 1 * 5607767491189295039711 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P08AtanReduced * ((q11EdgeS003G025082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6059342658601795039711) (5607767491189295039711) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22431069964757180158844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5607767491189295039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24237370634407180158844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6059342658601795039711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1617435187410704960289 : Int) * 5607767491189295039711 * (24237370634407180158844 : Int) = (1617435187410704960289 : Int) * 22431069964757180158844 * (6059342658601795039711 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P08AtanReduced - ((q11EdgeS003G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P08AtanReduced * ((q11EdgeS003G025082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1617435187410704960289) (24237370634407180158844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P08AtanRatio = N3.frac (1617435187410704960289) (24237370634407180158844) := rfl
  have hInt35 : (24237370634407180158844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24237370634407180158844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1617435187410704960289 : Int) * 24237370634407180158844 = (1617435187410704960289 : Int) * 24237370634407180158844 := rfl
  have hBridge38 : ((q11EdgeS003G025082P08AtanReduced - ((q11EdgeS003G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P08AtanReduced * ((q11EdgeS003G025082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P08AtanDown_exact : rdn q11EdgeS003G025082P08AtanRatio = q11EdgeS003G025082P08AtanDown := by
  have hBridge1 : q11EdgeS003G025082P08AtanRatio = N3.frac (1617435187410704960289) (24237370634407180158844) := rfl
  have hInt2 : 0 < (24237370634407180158844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73373833430 : Int) * 24237370634407180158844 ≤ (1617435187410704960289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21957969764015232032344 rfl
  have hInt4 : (1617435187410704960289 : Int) * 1099511627776 < ((73373833430 : Int)+1) * 24237370634407180158844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2279400870391948126499 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P08AtanRatio) = N3.frac (73373833430) 1099511627776 := root129_rdn_cert (73373833430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73373833430 : Int) * 549755813888 = (36686916715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P08AtanRatio) = q11EdgeS003G025082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P08AtanUp_exact : rup q11EdgeS003G025082P08AtanRatio = q11EdgeS003G025082P08AtanUp := by
  have hBridge1 : q11EdgeS003G025082P08AtanRatio = N3.frac (1617435187410704960289) (24237370634407180158844) := rfl
  have hInt2 : 0 < (24237370634407180158844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73373833431 : Int)-1) * 24237370634407180158844 < (1617435187410704960289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21957969764015232032343 rfl
  have hInt4 : (1617435187410704960289 : Int) * 1099511627776 ≤ (73373833431 : Int) * 24237370634407180158844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2279400870391948126500 rfl
  have hBridge5 : (rup q11EdgeS003G025082P08AtanRatio) = N3.frac (73373833431) 1099511627776 := root129_rup_cert (73373833431 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P08AtanUp = N3.frac (73373833431) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73373833431 : Int) * 1099511627776 = (73373833431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P08AtanRatio) = q11EdgeS003G025082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P08AtanH0 : Rat := ((1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G025082P08AtanH1 : Rat := ((1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G025082P08AtanH2 : Rat := ((19070994395953640802781242748047229134431136793316315846526395728673634637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G025082P08AtanH3 : Rat := ((9011833267079252516634504083573227244276869316239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G025082P08AtanH4 : Rat := ((3312432635217750112920959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G025082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P08AtanP1 : Rat := ((1345929858053346391225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G025082P08AtanP2 : Rat := ((1811527182799501165535399229556730757000625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G025082P08AtanP3 : Rat := ((2438188524005111084008238658922094924600580654456195748819515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G025082P08AtanP4 : Rat := ((3281630734021497311455316688820212995552207639614104063883641090826738962446250390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G025082P08AtanP5 : Rat := ((4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G025082P08AtanP6 : Rat := ((5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G025082P08AtanH6_exact : hsum (-q11EdgeS003G025082P08AtanDown ^ 2) 6 0 = q11EdgeS003G025082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge8 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (-1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P08AtanH5_exact : hsum (-q11EdgeS003G025082P08AtanDown ^ 2) 5 1 = q11EdgeS003G025082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge8 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (-1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1345929858053346391225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH6)) = q11EdgeS003G025082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P08AtanDown ^ 2) 5 0 q11EdgeS003G025082P08AtanH6 q11EdgeS003G025082P08AtanH5 q11EdgeS003G025082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_12fae53cf63a910f : q11EdgeS003G025082P08AtanH4 = N3.frac (3312432635217750112920959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanH4_exact : hsum (-q11EdgeS003G025082P08AtanDown ^ 2) 4 2 = q11EdgeS003G025082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge8 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (-1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P08AtanH4 = N3.frac (3312432635217750112920959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_12fae53cf63a910f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1345929858053346391225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1345929858053346391225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH5) = N3.frac (-1345929858053346391225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1345929858053346391225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312432635217750112920959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH5)) = N3.frac (3312432635217750112920959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312432635217750112920959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312432635217750112920959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH5)) = q11EdgeS003G025082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P08AtanDown ^ 2) 4 1 q11EdgeS003G025082P08AtanH5 q11EdgeS003G025082P08AtanH4 q11EdgeS003G025082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3e6d6c9ecbf6b9fa : q11EdgeS003G025082P08AtanH3 = N3.frac (9011833267079252516634504083573227244276869316239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanH3_exact : hsum (-q11EdgeS003G025082P08AtanDown ^ 2) 3 3 = q11EdgeS003G025082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge8 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (-1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P08AtanH3 = N3.frac (9011833267079252516634504083573227244276869316239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3e6d6c9ecbf6b9fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P08AtanH4 = N3.frac (3312432635217750112920959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_12fae53cf63a910f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1345929858053346391225 : Int) * (3312432635217750112920959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4458301986529898535827974122681991406316184775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH4) = N3.frac (-4458301986529898535827974122681991406316184775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4458301986529898535827974122681991406316184775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9011833267079252516634504083573227244276869316239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH4)) = N3.frac (9011833267079252516634504083573227244276869316239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9011833267079252516634504083573227244276869316239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9011833267079252516634504083573227244276869316239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH4)) = q11EdgeS003G025082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P08AtanDown ^ 2) 3 2 q11EdgeS003G025082P08AtanH4 q11EdgeS003G025082P08AtanH3 q11EdgeS003G025082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e7afef653522dfa : q11EdgeS003G025082P08AtanH2 = N3.frac (19070994395953640802781242748047229134431136793316315846526395728673634637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanH2_exact : hsum (-q11EdgeS003G025082P08AtanDown ^ 2) 2 4 = q11EdgeS003G025082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge8 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (-1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P08AtanH2 = N3.frac (19070994395953640802781242748047229134431136793316315846526395728673634637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e7afef653522dfa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P08AtanH3 = N3.frac (9011833267079252516634504083573227244276869316239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3e6d6c9ecbf6b9fa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1345929858053346391225 : Int) * (9011833267079252516634504083573227244276869316239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12129295469960403197580100436937083952667455507999136876824283939602775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH3) = N3.frac (-12129295469960403197580100436937083952667455507999136876824283939602775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12129295469960403197580100436937083952667455507999136876824283939602775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19070994395953640802781242748047229134431136793316315846526395728673634637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH3)) = N3.frac (19070994395953640802781242748047229134431136793316315846526395728673634637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19070994395953640802781242748047229134431136793316315846526395728673634637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19070994395953640802781242748047229134431136793316315846526395728673634637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH3)) = q11EdgeS003G025082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P08AtanDown ^ 2) 2 3 q11EdgeS003G025082P08AtanH3 q11EdgeS003G025082P08AtanH2 q11EdgeS003G025082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_683390689f3b06b8 : q11EdgeS003G025082P08AtanH1 = N3.frac (1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanH1_exact : hsum (-q11EdgeS003G025082P08AtanDown ^ 2) 1 5 = q11EdgeS003G025082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge8 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (-1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P08AtanH1 = N3.frac (1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_683390689f3b06b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P08AtanH2 = N3.frac (19070994395953640802781242748047229134431136793316315846526395728673634637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e7afef653522dfa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1345929858053346391225 : Int) * (19070994395953640802781242748047229134431136793316315846526395728673634637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-5133644156056409653673337907234205625985476889037877175519233149333995151830456841937622572065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH2) = N3.frac (-5133644156056409653673337907234205625985476889037877175519233149333995151830456841937622572065) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-5133644156056409653673337907234205625985476889037877175519233149333995151830456841937622572065 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH2)) = N3.frac (1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH2)) = q11EdgeS003G025082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P08AtanDown ^ 2) 1 4 q11EdgeS003G025082P08AtanH2 q11EdgeS003G025082P08AtanH1 q11EdgeS003G025082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b133331a00c5a073 : q11EdgeS003G025082P08AtanH0 = N3.frac (1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanH0_exact : hsum (-q11EdgeS003G025082P08AtanDown ^ 2) 0 6 = q11EdgeS003G025082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge8 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (-1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P08AtanH0 = N3.frac (1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b133331a00c5a073
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P08AtanH1 = N3.frac (1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_683390689f3b06b8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1345929858053346391225 : Int) * (1922260907788202297507459529769197585285048681956223020706381592658997085533044414467844573062111 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2587228350760871894782881848045279657167570610367367922606478508287291698050029769613379766787060370187302469630375975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH1) = N3.frac (-2587228350760871894782881848045279657167570610367367922606478508287291698050029769613379766787060370187302469630375975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2587228350760871894782881848045279657167570610367367922606478508287291698050029769613379766787060370187302469630375975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH1)) = N3.frac (1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P08AtanDown ^ 2)) * q11EdgeS003G025082P08AtanH1)) = q11EdgeS003G025082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P08AtanDown ^ 2) 0 5 q11EdgeS003G025082P08AtanH1 q11EdgeS003G025082P08AtanH0 q11EdgeS003G025082P08AtanH1_exact hBridge33
theorem q11EdgeS003G025082P08AtanP0_exact : (q11EdgeS003G025082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7d12c70a944ac5d2 : q11EdgeS003G025082P08AtanP1 = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanP1_exact : (q11EdgeS003G025082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P08AtanP1 = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d12c70a944ac5d2
  have hBridge2 : q11EdgeS003G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge10 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1345929858053346391225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P08AtanP0 * (q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1345929858053346391225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1345929858053346391225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P08AtanP0 * (q11EdgeS003G025082P08AtanDown ^ 2)) = q11EdgeS003G025082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08AtanDown ^ 2) 0 q11EdgeS003G025082P08AtanP0 q11EdgeS003G025082P08AtanP1 q11EdgeS003G025082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a56b59169eebaf9f : q11EdgeS003G025082P08AtanP2 = N3.frac (1811527182799501165535399229556730757000625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanP2_exact : (q11EdgeS003G025082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P08AtanP2 = N3.frac (1811527182799501165535399229556730757000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a56b59169eebaf9f
  have hBridge2 : q11EdgeS003G025082P08AtanP1 = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7d12c70a944ac5d2
  have hBridge3 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge10 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1345929858053346391225 : Int) * (1345929858053346391225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1811527182799501165535399229556730757000625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P08AtanP1 * (q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (1811527182799501165535399229556730757000625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1811527182799501165535399229556730757000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1811527182799501165535399229556730757000625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P08AtanP1 * (q11EdgeS003G025082P08AtanDown ^ 2)) = q11EdgeS003G025082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08AtanDown ^ 2) 1 q11EdgeS003G025082P08AtanP1 q11EdgeS003G025082P08AtanP2 q11EdgeS003G025082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c5b87b9fd33b0d73 : q11EdgeS003G025082P08AtanP3 = N3.frac (2438188524005111084008238658922094924600580654456195748819515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanP3_exact : (q11EdgeS003G025082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P08AtanP3 = N3.frac (2438188524005111084008238658922094924600580654456195748819515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c5b87b9fd33b0d73
  have hBridge2 : q11EdgeS003G025082P08AtanP2 = N3.frac (1811527182799501165535399229556730757000625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a56b59169eebaf9f
  have hBridge3 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge10 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1811527182799501165535399229556730757000625 : Int) * (1345929858053346391225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2438188524005111084008238658922094924600580654456195748819515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P08AtanP2 * (q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (2438188524005111084008238658922094924600580654456195748819515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2438188524005111084008238658922094924600580654456195748819515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2438188524005111084008238658922094924600580654456195748819515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P08AtanP2 * (q11EdgeS003G025082P08AtanDown ^ 2)) = q11EdgeS003G025082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08AtanDown ^ 2) 2 q11EdgeS003G025082P08AtanP2 q11EdgeS003G025082P08AtanP3 q11EdgeS003G025082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b24411fb5a8af724 : q11EdgeS003G025082P08AtanP4 = N3.frac (3281630734021497311455316688820212995552207639614104063883641090826738962446250390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanP4_exact : (q11EdgeS003G025082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P08AtanP4 = N3.frac (3281630734021497311455316688820212995552207639614104063883641090826738962446250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b24411fb5a8af724
  have hBridge2 : q11EdgeS003G025082P08AtanP3 = N3.frac (2438188524005111084008238658922094924600580654456195748819515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c5b87b9fd33b0d73
  have hBridge3 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge10 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2438188524005111084008238658922094924600580654456195748819515625 : Int) * (1345929858053346391225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3281630734021497311455316688820212995552207639614104063883641090826738962446250390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P08AtanP3 * (q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (3281630734021497311455316688820212995552207639614104063883641090826738962446250390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3281630734021497311455316688820212995552207639614104063883641090826738962446250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3281630734021497311455316688820212995552207639614104063883641090826738962446250390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P08AtanP3 * (q11EdgeS003G025082P08AtanDown ^ 2)) = q11EdgeS003G025082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08AtanDown ^ 2) 3 q11EdgeS003G025082P08AtanP3 q11EdgeS003G025082P08AtanP4 q11EdgeS003G025082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_07014d52f015f1fb : q11EdgeS003G025082P08AtanP5 = N3.frac (4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanP5_exact : (q11EdgeS003G025082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P08AtanP5 = N3.frac (4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07014d52f015f1fb
  have hBridge2 : q11EdgeS003G025082P08AtanP4 = N3.frac (3281630734021497311455316688820212995552207639614104063883641090826738962446250390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b24411fb5a8af724
  have hBridge3 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge10 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3281630734021497311455316688820212995552207639614104063883641090826738962446250390625 : Int) * (1345929858053346391225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P08AtanP4 * (q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P08AtanP4 * (q11EdgeS003G025082P08AtanDown ^ 2)) = q11EdgeS003G025082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08AtanDown ^ 2) 4 q11EdgeS003G025082P08AtanP4 q11EdgeS003G025082P08AtanP5 q11EdgeS003G025082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_82ae007cd7854842 : q11EdgeS003G025082P08AtanP6 = N3.frac (5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanP6_exact : (q11EdgeS003G025082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P08AtanP6 = N3.frac (5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_82ae007cd7854842
  have hBridge2 : q11EdgeS003G025082P08AtanP5 = N3.frac (4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_07014d52f015f1fb
  have hBridge3 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36686916715 : Int) * (36686916715 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1345929858053346391225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P08AtanDown ^ 2) = (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanDown) := pow_two q11EdgeS003G025082P08AtanDown
  have hBridge10 : (q11EdgeS003G025082P08AtanDown ^ 2) = N3.frac (1345929858053346391225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4416844788025052802347530877466000462821412126120883511155419785319196984837078096267959037622590322265625 : Int) * (1345929858053346391225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P08AtanP5 * (q11EdgeS003G025082P08AtanDown ^ 2)) = N3.frac (5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P08AtanP5 * (q11EdgeS003G025082P08AtanDown ^ 2)) = q11EdgeS003G025082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P08AtanDown ^ 2) 5 q11EdgeS003G025082P08AtanP5 q11EdgeS003G025082P08AtanP6 q11EdgeS003G025082P08AtanP5_exact hBridge19
def q11EdgeS003G025082P08AtanSeries : QI := ⟨((251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985 : Rat) / (9009 * 2 ^ 507)), ((251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G025082P08AtanShifted : QI := ⟨((560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G025082P08AtanPositive : QI := ⟨((2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G025082P08AtanValue : QI := ⟨((173060841593 : Rat) / 137438953472), ((692243366373 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_acbee670fa916360 : q11EdgeS003G025082P08AtanSeries.lo = N3.frac (251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8e0e9d84f4fa629 : q11EdgeS003G025082P08AtanSeries.hi = N3.frac (251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanSeries_exact : atser q11EdgeS003G025082P08AtanRatio = q11EdgeS003G025082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P08AtanRatio q11EdgeS003G025082P08AtanDown q11EdgeS003G025082P08AtanUp q11EdgeS003G025082P08AtanH0 q11EdgeS003G025082P08AtanP6 q11EdgeS003G025082P08AtanSeries
    q11EdgeS003G025082P08AtanDown_exact q11EdgeS003G025082P08AtanUp_exact q11EdgeS003G025082P08AtanH0_exact q11EdgeS003G025082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P08AtanDown = N3.frac (36686916715) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082P08AtanUp = N3.frac (73373833431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P08AtanH0 = N3.frac (1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b133331a00c5a073
  have hBridge7 : q11EdgeS003G025082P08AtanP6 = N3.frac (5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_82ae007cd7854842
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (36686916715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36686916715 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G025082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (36686916715 : Int) * (1744970550471727070128217104673524279825729025513316122694236230556818960311394255267832157169868718130868262156457527257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (64017589255283954984004865290596022519496875473165138716750166000973555272277011508540408368689763769550974404370743601912401400755 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanH0) = N3.frac (64017589255283954984004865290596022519496875473165138716750166000973555272277011508540408368689763769550974404370743601912401400755) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36686916715 : Int) * (5944763278590222148748200962453743383355226299595060953590959261013805958122540069100803598466578405292436091760730859619140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (218095035292029822584473590215623325545135504513221639429740002585771445650812405279351526556515663665981118117886030754377768729248046875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanP6) = N3.frac (218095035292029822584473590215623325545135504513221639429740002585771445650812405279351526556515663665981118117886030754377768729248046875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (218095035292029822584473590215623325545135504513221639429740002585771445650812405279351526556515663665981118117886030754377768729248046875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (218095035292029822584473590215623325545135504513221639429740002585771445650812405279351526556515663665981118117886030754377768729248046875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanP6) / (13 : Rat)) = N3.frac (218095035292029822584473590215623325545135504513221639429740002585771445650812405279351526556515663665981118117886030754377768729248046875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((64017589255283954984004865290596022519496875473165138716750166000973555272277011508540408368689763769550974404370743601912401400755 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (218095035292029822584473590215623325545135504513221639429740002585771445650812405279351526556515663665981118117886030754377768729248046875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanH0) - ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanP6) / (13 : Rat))) = N3.frac (251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((64017589255283954984004865290596022519496875473165138716750166000973555272277011508540408368689763769550974404370743601912401400755 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (218095035292029822584473590215623325545135504513221639429740002585771445650812405279351526556515663665981118117886030754377768729248046875 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (251525678820639859713426348674714438209460931168271456642177854083643760999617698142250426393137292178233857657355559486337848491496775525326366312232563735 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanH0) + ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanP6) / (13 : Rat))) = N3.frac (251525678820639859713426348674714438209460931168271456642177854083643760999617698142250426393137292178233857657355559486337848491496775525326366312232563735) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73373833431 : Int) * 549755813888 - (36686916715 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G025082P08AtanUp - q11EdgeS003G025082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((251525678820639859713426348674714438209460931168271456642177854083643760999617698142250426393137292178233857657355559486337848491496775525326366312232563735 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanH0) + ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P08AtanUp - q11EdgeS003G025082P08AtanDown)) = N3.frac (251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G025082P08AtanSeries.lo = N3.frac (251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acbee670fa916360
  have hBridge52 : q11EdgeS003G025082P08AtanSeries.hi = N3.frac (251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e0e9d84f4fa629
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanH0) - ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanP6) / (13 : Rat))) = q11EdgeS003G025082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanH0) + ((q11EdgeS003G025082P08AtanDown * q11EdgeS003G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P08AtanUp - q11EdgeS003G025082P08AtanDown)) = q11EdgeS003G025082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cde94d610c35d4fd : q11EdgeS003G025082P08AtanShifted.lo = N3.frac (560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00c6ecb4d24e107d : q11EdgeS003G025082P08AtanShifted.hi = N3.frac (560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanShifted_exact : atanS q11EdgeS003G025082P08AtanReduced = q11EdgeS003G025082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P08AtanReduced q11EdgeS003G025082P08AtanRatio q11EdgeS003G025082P08AtanIndex q11EdgeS003G025082P08AtanSeries q11EdgeS003G025082P08AtanShifted
    q11EdgeS003G025082P08AtanIndex_exact q11EdgeS003G025082P08AtanRatio_exact q11EdgeS003G025082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P08AtanSeries.lo = N3.frac (251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_acbee670fa916360
  have hBridge9 : q11EdgeS003G025082P08AtanSeries.hi = N3.frac (251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8e0e9d84f4fa629
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (251525678820639557433707433921380336129064892314342251084368598758451511379974114263026754367143574997018050326645718436508137101458149957738907574439594985 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P08AtanSeries.lo) = N3.frac (560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (251525678824072944758567556439914244049696116135128038754881555877844218158951801413127778501494694239085786266752395524237354383301596181197302367203800087 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P08AtanSeries.hi) = N3.frac (560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P08AtanShifted.lo = N3.frac (560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cde94d610c35d4fd
  have hBridge21 : q11EdgeS003G025082P08AtanShifted.hi = N3.frac (560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00c6ecb4d24e107d
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P08AtanSeries.lo) = q11EdgeS003G025082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P08AtanSeries.hi) = q11EdgeS003G025082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_64be531aeef874e9 : q11EdgeS003G025082P08AtanPositive.lo = N3.frac (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c39a445644fdb002 : q11EdgeS003G025082P08AtanPositive.hi = N3.frac (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P08AtanPositive_exact : atanP q11EdgeS003G025082P08AtanMagnitude = q11EdgeS003G025082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P08AtanMagnitude q11EdgeS003G025082P08AtanReduced q11EdgeS003G025082P08AtanShifted q11EdgeS003G025082P08AtanPositive
    q11EdgeS003G025082P08AtanReduced_exact q11EdgeS003G025082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P08AtanMagnitude = N3.frac (5607767491189295039711) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (5607767491189295039711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3801466821539295039710 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P08AtanShifted.lo = N3.frac (560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cde94d610c35d4fd
  have hBridge24 : q11EdgeS003G025082P08AtanShifted.hi = N3.frac (560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00c6ecb4d24e107d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (560880081703983754354293193706252864310110413826011992988818623178056917568071171419217346461923729984305597300036486215435175431999338175778451352445558589460993404599299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P08AtanShifted.hi) = N3.frac (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (560880081702346587695696412752327153870423579838137930018816063737086491354223934802364295327082571219135861731456679339737593261039114727279135810031366977436464998220797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P08AtanShifted.lo) = N3.frac (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P08AtanPositive.lo = N3.frac (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64be531aeef874e9
  have hBridge46 : q11EdgeS003G025082P08AtanPositive.hi = N3.frac (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c39a445644fdb002
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P08AtanShifted.hi) = q11EdgeS003G025082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P08AtanShifted.lo) = q11EdgeS003G025082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P08AtanValue_exact : atanI q11EdgeS003G025082P08AtanArgument = q11EdgeS003G025082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P08AtanArgument q11EdgeS003G025082P08AtanMagnitude q11EdgeS003G025082P08AtanPositive q11EdgeS003G025082P08AtanValue
    q11EdgeS003G025082P08AtanMagnitude_exact q11EdgeS003G025082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P08AtanArgument = N3.frac (5607767491189295039711) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (5607767491189295039711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5607767491189295039711 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P08AtanPositive.lo = N3.frac (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64be531aeef874e9
  have hBridge10 : q11EdgeS003G025082P08AtanPositive.hi = N3.frac (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c39a445644fdb002
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1384486732744 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 197019409791947571569888731585749210850196189140065753741661562469982109879076224759747419348880758629049970202905115092687191609253003085746130505872551962030907857043456 rfl
  have hInt13 : (2266435955705744874792797703249972533264283240218412635659592305370846543636116042033981621763160175226470382436029565348313508095799989876846520812912710959304255586141181 : Int) * 1099511627776 < ((1384486732744 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1602905882355045965231187072779475445053107533565132652536107720682976225802668957426738192331055188134398402435351029909878620416008319303013434011503448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P08AtanPositive.lo) = N3.frac (1384486732744) 1099511627776 := root129_rdn_cert (1384486732744 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1384486732746 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 197177905274489464672050937701343152458068327373961356330048340098254986801269896711345688534313268241316989753088433482248748401187335540982313185947942237953751030693887 rfl
  have hInt17 : (2266435955707382041460394110664633211387975453228112821909111383425342961881352125066599464576410059902572546063009051957828332129951494050358665415453209183272581815106563 : Int) * 1099511627776 ≤ (1384486732746 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1602747386872504072129024866663881503445235395331237049947720943054703348880475285475139923145622678522131382885167711520317063624073986847777251331428057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G025082P08AtanPositive.hi) = N3.frac (1384486732746) 1099511627776 := root129_rup_cert (1384486732746 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P08AtanValue.lo = N3.frac (173060841593) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G025082P08AtanValue.hi = N3.frac (692243366373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1384486732744 : Int) * 137438953472 = (173060841593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P08AtanPositive.lo) = q11EdgeS003G025082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1384486732746 : Int) * 549755813888 = (692243366373 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P08AtanPositive.hi) = q11EdgeS003G025082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P08 : EV := ⟨⟨((-547364661851 : Rat) / 1099511627776), ((-547364661831 : Rat) / 1099511627776)⟩, ⟨((76685789765 : Rat) / 549755813888), ((306743159093 : Rat) / 2199023255552)⟩, ⟨((173060841593 : Rat) / 137438953472), ((692243366373 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G025082P08AtU_exact : edge q11EdgeS003G025082P08U q11EdgeS003G025082Y = q11EdgeS003G025082P08 := by
  refine q11Edge082_exact q11EdgeS003G025082P08U q11EdgeS003G025082Y q11EdgeS003G025082P08LogArgument q11EdgeS003G025082P08AtanArgument q11EdgeS003G025082P08LogValue q11EdgeS003G025082P08AtanValue q11EdgeS003G025082P08
    q11EdgeS003G025082P08LogArgument_exact q11EdgeS003G025082P08AtanArgument_exact q11EdgeS003G025082P08LogValue_exact q11EdgeS003G025082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P08U = N3.frac (5607767491189295039711) (5124434015719686445000) := rfl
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
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (5607767491189295039711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5607767491189295039711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P08LogValue.lo = N3.frac (76685789765) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G025082P08LogValue.hi = N3.frac (306743159093) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (76685789765 : Int) * (549755813888 : Int) = (76685789765 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.lo) = N3.frac (76685789765) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (306743159093 : Int) * (2199023255552 : Int) = (306743159093 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.hi) = N3.frac (306743159093) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P08AtanValue.lo = N3.frac (173060841593) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G025082P08AtanValue.hi = N3.frac (692243366373) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((76685789765 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-473070024123 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.lo) - (1 : Rat)) = N3.frac (-473070024123) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2817187393027328407635136348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5607767491189295039711 : Int) * (-473070024123 : Int) * (2817187393027328407635136348160000 : Int) = (-2652866702333094994395447012948453 : Int) * 5124434015719686445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2652866702333094994395447012948453) (2817187393027328407635136348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1100463825401300159232475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (173060841593 : Int) * (1100463825401300159232475136 : Int) = (488437365718169488675703125 : Int) * 1024886803143937289 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P08AtanValue.lo) = N3.frac (488437365718169488675703125) (1100463825401300159232475136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2817187393027328407635136348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1100463825401300159232475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2817187393027328407635136348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2652866702333094994395447012948453 : Int) * 1100463825401300159232475136 + (488437365718169488675703125 : Int) * 2817187393027328407635136348160000) * (2817187393027328407635136348160000 : Int) = (-1402467046094581103385647012948453 : Int) * 2817187393027328407635136348160000 * 1100463825401300159232475136 := rfl
  have hBridge57 : ((q11EdgeS003G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P08AtanValue.lo)) = N3.frac (-1402467046094581103385647012948453) (2817187393027328407635136348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((306743159093 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1892280096459 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1892280096459) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5607767491189295039711 : Int) * (-1892280096459 : Int) * (11268749572109313630540545392640000 : Int) = (-10611466809147323650372541315483349 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10611466809147323650372541315483349) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (692243366373 : Int) * (4401855301605200636929900544 : Int) = (1953749462875500299499140625 : Int) * 1024886803143937289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P08AtanValue.hi) = N3.frac (1953749462875500299499140625) (4401855301605200636929900544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10611466809147323650372541315483349 : Int) * 4401855301605200636929900544 + (1953749462875500299499140625 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-5609868184186042883654741315483349 : Int) * 11268749572109313630540545392640000 * 4401855301605200636929900544 := rfl
  have hBridge77 : ((q11EdgeS003G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P08AtanValue.hi)) = N3.frac (-5609868184186042883654741315483349) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2817187393027328407635136348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-547364661851 : Int) * 2817187393027328407635136348160000 ≤ (-1402467046094581103385647012948453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1652556410729801914971698833129472 rfl
  have hInt80 : (-1402467046094581103385647012948453 : Int) * 1099511627776 < ((-547364661851 : Int)+1) * 2817187393027328407635136348160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1164630982297526492663437515030527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P08AtanValue.lo))) = N3.frac (-547364661851) 1099511627776 := root129_rdn_cert (-547364661851 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-547364661831 : Int)-1) * 11268749572109313630540545392640000 < (-5609868184186042883654741315483349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919761691088208439942650502578175 rfl
  have hInt84 : (-5609868184186042883654741315483349 : Int) * 1099511627776 ≤ (-547364661831 : Int) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7348987881021105190597894890061824 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P08AtanValue.hi))) = N3.frac (-547364661831) 1099511627776 := root129_rup_cert (-547364661831 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P08.g.lo = N3.frac (-547364661851) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-547364661851 : Int) * 1099511627776 = (-547364661851 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P08AtanValue.lo))) = q11EdgeS003G025082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P08.g.hi = N3.frac (-547364661831) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-547364661831 : Int) * 1099511627776 = (-547364661831 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P08AtanValue.hi))) = q11EdgeS003G025082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P08.l.lo = N3.frac (76685789765) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (76685789765 : Int) * 549755813888 = (76685789765 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.lo) = q11EdgeS003G025082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P08.l.hi = N3.frac (306743159093) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (306743159093 : Int) * 2199023255552 = (306743159093 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P08LogValue.hi) = q11EdgeS003G025082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P08.a.lo = N3.frac (173060841593) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (173060841593 : Int) * 137438953472 = (173060841593 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G025082P08AtanValue.lo = q11EdgeS003G025082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P08.a.hi = N3.frac (692243366373) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (692243366373 : Int) * 549755813888 = (692243366373 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G025082P08AtanValue.hi = q11EdgeS003G025082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P08_exact : edge (q11EdgeS003G025082X - pinnedEdge 8) q11EdgeS003G025082Y = q11EdgeS003G025082P08 := by
  rw [q11EdgeS003G025082P08U_exact]
  exact q11EdgeS003G025082P08AtU_exact

end Li2Lean.P0.Q11Data
end
