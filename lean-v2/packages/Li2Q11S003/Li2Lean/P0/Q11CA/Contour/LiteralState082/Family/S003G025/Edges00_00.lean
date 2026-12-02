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
def q11EdgeS003G025082P00U : Rat := ((10732201506908981484711 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082P00LogArgument : Rat := ((118442871294077451386231767689079413926753521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082P00AtanArgument : Rat := ((10732201506908981484711 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082P00U_exact : q11EdgeS003G025082X - pinnedEdge 0 = q11EdgeS003G025082P00U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 32 - (8 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (10732201506908981484711 : Int) * 5124434015719686445000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G025082X - pinnedEdge 0) = N3.frac (10732201506908981484711) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082P00U = N3.frac (10732201506908981484711) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10732201506908981484711 : Int) * 5124434015719686445000 = (10732201506908981484711 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X - pinnedEdge 0) = q11EdgeS003G025082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082P00LogArgument_exact : q11EdgeS003G025082P00U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082P00LogArgument := by
  have hBridge1 : q11EdgeS003G025082P00U = N3.frac (10732201506908981484711) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10732201506908981484711 : Int) * (10732201506908981484711 : Int) * (26259823981464991623302801929116738025000000 : Int) = (115180149184899412955109267689079413926753521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082P00U * q11EdgeS003G025082P00U) = N3.frac (115180149184899412955109267689079413926753521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00U ^ 2) = (q11EdgeS003G025082P00U * q11EdgeS003G025082P00U) := pow_two q11EdgeS003G025082P00U
  have hBridge8 : (q11EdgeS003G025082P00U ^ 2) = N3.frac (115180149184899412955109267689079413926753521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((115180149184899412955109267689079413926753521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (118442871294077451386231767689079413926753521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082P00U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (118442871294077451386231767689079413926753521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082P00LogArgument = N3.frac (118442871294077451386231767689079413926753521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118442871294077451386231767689079413926753521 : Int) * 26259823981464991623302801929116738025000000 = (118442871294077451386231767689079413926753521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082P00U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082P00AtanArgument_exact : q11EdgeS003G025082P00U / q11EdgeS003G025082Y = q11EdgeS003G025082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G025082P00U = N3.frac (10732201506908981484711) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10732201506908981484711 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (10732201506908981484711 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082P00U / q11EdgeS003G025082Y) = N3.frac (10732201506908981484711) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082P00AtanArgument = N3.frac (10732201506908981484711) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10732201506908981484711 : Int) * 1806300669650000000000 = (10732201506908981484711 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082P00U / q11EdgeS003G025082Y) = q11EdgeS003G025082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082P00LogK : Int := 2
def q11EdgeS003G025082P00LogDown : Rat := ((619907592997 : Rat) / 549755813888)
def q11EdgeS003G025082P00LogUp : Rat := ((1239815185995 : Rat) / 1099511627776)
def q11EdgeS003G025082P00LogY : Rat := ((70151779109 : Rat) / 1169663406885)
theorem q11EdgeS003G025082P00LogK_exact : logRed q11EdgeS003G025082P00LogArgument = q11EdgeS003G025082P00LogK := by
  have hBridge1 : q11EdgeS003G025082P00LogArgument = N3.frac (118442871294077451386231767689079413926753521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5443443793098704795221537923852960959388881 : Int) * 118442871294077451386231767689079413926753521 + (-24552225218173981663075365259484820951933379 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082P00LogArgument.num = (118442871294077451386231767689079413926753521 : Int) ∧ q11EdgeS003G025082P00LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (5443443793098704795221537923852960959388881) (-24552225218173981663075365259484820951933379) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 118442871294077451386231767689079413926753521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (118442871294077451386231767689079413926753521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 118442871294077451386231767689079413926753521 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (118442871294077451386231767689079413926753521 : Int) * 1 * (105039295925859966493211207716466952100000000 : Int) = (118442871294077451386231767689079413926753521 : Int) * 26259823981464991623302801929116738025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082P00LogArgument / pow2z (2 : Int)) = N3.frac (118442871294077451386231767689079413926753521) (105039295925859966493211207716466952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (118442871294077451386231767689079413926753521 : Int) * 3 ≤ (4 : Int) * 105039295925859966493211207716466952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64828569821207511814149527798629566619739437 rfl
  have hBridge42 : (q11EdgeS003G025082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (105039295925859966493211207716466952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105039295925859966493211207716466952099999999 rfl
  have hInt45 : (2 : Int) * 105039295925859966493211207716466952100000000 ≤ (118442871294077451386231767689079413926753521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145250022030512421172272887634304337580260563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G025082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 118442871294077451386231767689079413926753521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G025082P00LogDown_exact : rdn (q11EdgeS003G025082P00LogArgument / pow2z q11EdgeS003G025082P00LogK) = q11EdgeS003G025082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogArgument = N3.frac (118442871294077451386231767689079413926753521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105039295925859966493211207716466952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118442871294077451386231767689079413926753521 : Int) * 1 * (105039295925859966493211207716466952100000000 : Int) = (118442871294077451386231767689079413926753521 : Int) * 26259823981464991623302801929116738025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P00LogArgument / pow2z q11EdgeS003G025082P00LogK) = N3.frac (118442871294077451386231767689079413926753521) (105039295925859966493211207716466952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105039295925859966493211207716466952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1239815185994 : Int) * 105039295925859966493211207716466952100000000 ≤ (118442871294077451386231767689079413926753521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15481369713937133304746031121059022449399296 rfl
  have hInt18 : (118442871294077451386231767689079413926753521 : Int) * 1099511627776 < ((1239815185994 : Int)+1) * 105039295925859966493211207716466952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89557926211922833188465176595407929650600703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082P00LogArgument / pow2z q11EdgeS003G025082P00LogK)) = N3.frac (1239815185994) 1099511627776 := root129_rdn_cert (1239815185994 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P00LogDown = N3.frac (619907592997) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1239815185994 : Int) * 549755813888 = (619907592997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082P00LogArgument / pow2z q11EdgeS003G025082P00LogK)) = q11EdgeS003G025082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P00LogUp_exact : rup (q11EdgeS003G025082P00LogArgument / pow2z q11EdgeS003G025082P00LogK) = q11EdgeS003G025082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogArgument = N3.frac (118442871294077451386231767689079413926753521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105039295925859966493211207716466952100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118442871294077451386231767689079413926753521 : Int) * 1 * (105039295925859966493211207716466952100000000 : Int) = (118442871294077451386231767689079413926753521 : Int) * 26259823981464991623302801929116738025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P00LogArgument / pow2z q11EdgeS003G025082P00LogK) = N3.frac (118442871294077451386231767689079413926753521) (105039295925859966493211207716466952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (105039295925859966493211207716466952100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1239815185995 : Int)-1) * 105039295925859966493211207716466952100000000 < (118442871294077451386231767689079413926753521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15481369713937133304746031121059022449399295 rfl
  have hInt18 : (118442871294077451386231767689079413926753521 : Int) * 1099511627776 ≤ (1239815185995 : Int) * 105039295925859966493211207716466952100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89557926211922833188465176595407929650600704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082P00LogArgument / pow2z q11EdgeS003G025082P00LogK)) = N3.frac (1239815185995) 1099511627776 := root129_rup_cert (1239815185995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082P00LogUp = N3.frac (1239815185995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1239815185995 : Int) * 1099511627776 = (1239815185995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082P00LogArgument / pow2z q11EdgeS003G025082P00LogK)) = q11EdgeS003G025082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082P00LogY_exact : logCoordinate q11EdgeS003G025082P00LogDown = q11EdgeS003G025082P00LogY := by
  have hBridge1 : q11EdgeS003G025082P00LogDown = N3.frac (619907592997) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((619907592997 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (70151779109 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082P00LogDown - (1 : Rat)) = N3.frac (70151779109) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((619907592997 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1169663406885 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082P00LogDown + (1 : Rat)) = N3.frac (1169663406885) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (70151779109 : Int) * 549755813888 * (1169663406885 : Int) = (70151779109 : Int) * 549755813888 * (1169663406885 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082P00LogDown - (1 : Rat)) / (q11EdgeS003G025082P00LogDown + (1 : Rat))) = N3.frac (70151779109) (1169663406885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082P00LogDown = ((q11EdgeS003G025082P00LogDown - (1 : Rat)) / (q11EdgeS003G025082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082P00LogDown = N3.frac (70151779109) (1169663406885) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt23 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70151779109 : Int) * 1169663406885 = (70151779109 : Int) * 1169663406885 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082P00LogDown = q11EdgeS003G025082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082P00LogH0 : Rat := ((369505840497306904612589185341216490305382296337364062730706763518469835789507122099564525664205242620027883892184377580732 : Rat) / 369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125)
def q11EdgeS003G025082P00LogH1 : Rat := ((90114654606778452198855349060596195630104395549588490196061629673964361883859370595868295753339247 : Rat) / 269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125)
def q11EdgeS003G025082P00LogH2 : Rat := ((39536998587913605593531097782018341659517328557243846778583325997266489312 : Rat) / 197176949784701824525427198660253034173494017085272393420558384359860203125)
def q11EdgeS003G025082P00LogH3 : Rat := ((20646822337301384295122240437811239288333322761927 : Rat) / 144123346499694400498111863737309202360051710848125)
def q11EdgeS003G025082P00LogH4 : Rat := ((1677058754274833008771156 : Rat) / 15049237339464075719435475)
def q11EdgeS003G025082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P00LogP1 : Rat := ((4921272112157928833881 : Rat) / 1368112485405825065403225)
def q11EdgeS003G025082P00LogP2 : Rat := ((24218919201903362075743433569915012493522161 : Rat) / 1871731772723303902572881347237781848831840400625)
def q11EdgeS003G025082P00LogP3 : Rat := ((119187891654933178769809348463022833254341858390651532953161136841 : Rat) / 2560739607593530188641911670912377067188233988120420693773485511167015625)
def q11EdgeS003G025082P00LogP4 : Rat := ((586556047308323384645171782312056829045276366316301508608202936928946860725987398109921 : Rat) / 3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625)
def q11EdgeS003G025082P00LogP5 : Rat := ((2886601917836038650888985088743915154677139683942833852380779532800215684360937825049666634678953126987033401 : Rat) / 4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625)
def q11EdgeS003G025082P00LogP6 : Rat := ((14205753517148090075936570084310616639459697709928926853304695770163118122223367914159268703560062339719122764112733608027527459281 : Rat) / 6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625)
theorem q11EdgeS003G025082P00LogH6_exact : hsum (q11EdgeS003G025082P00LogY ^ 2) 6 0 = q11EdgeS003G025082P00LogH6 := by
  have hBridge1 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt2 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge6 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge8 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082P00LogH5_exact : hsum (q11EdgeS003G025082P00LogY ^ 2) 5 1 = q11EdgeS003G025082P00LogH5 := by
  have hBridge1 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt2 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge6 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge8 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4921272112157928833881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1368112485405825065403225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH6)) = q11EdgeS003G025082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 5 0 q11EdgeS003G025082P00LogH6 q11EdgeS003G025082P00LogH5 q11EdgeS003G025082P00LogH6_exact hBridge32
theorem q11EdgeS003G025082P00LogH4_exact : hsum (q11EdgeS003G025082P00LogY ^ 2) 4 2 = q11EdgeS003G025082P00LogH4 := by
  have hBridge1 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt2 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge6 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge8 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogH4 = N3.frac (1677058754274833008771156) (15049237339464075719435475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15049237339464075719435475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4921272112157928833881 : Int) * (1 : Int) * (15049237339464075719435475 : Int) = (4921272112157928833881 : Int) * 1368112485405825065403225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH5) = N3.frac (4921272112157928833881) (15049237339464075719435475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15049237339464075719435475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15049237339464075719435475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15049237339464075719435475 + (4921272112157928833881 : Int) * 9) * (15049237339464075719435475 : Int) = (1677058754274833008771156 : Int) * 9 * 15049237339464075719435475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH5)) = N3.frac (1677058754274833008771156) (15049237339464075719435475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15049237339464075719435475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15049237339464075719435475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1677058754274833008771156 : Int) * 15049237339464075719435475 = (1677058754274833008771156 : Int) * 15049237339464075719435475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH5)) = q11EdgeS003G025082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 4 1 q11EdgeS003G025082P00LogH5 q11EdgeS003G025082P00LogH4 q11EdgeS003G025082P00LogH5_exact hBridge32
theorem q11EdgeS003G025082P00LogH3_exact : hsum (q11EdgeS003G025082P00LogY ^ 2) 3 3 = q11EdgeS003G025082P00LogH3 := by
  have hBridge1 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt2 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge6 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge8 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogH3 = N3.frac (20646822337301384295122240437811239288333322761927) (144123346499694400498111863737309202360051710848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P00LogH4 = N3.frac (1677058754274833008771156) (15049237339464075719435475) := rfl
  have hInt19 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15049237339464075719435475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20589049499956342928301694819615600337150244406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4921272112157928833881 : Int) * (1677058754274833008771156 : Int) * (20589049499956342928301694819615600337150244406875 : Int) = (8253262477863052402935088313662707311868336436 : Int) * 1368112485405825065403225 * 15049237339464075719435475 := rfl
  have hBridge23 : ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH4) = N3.frac (8253262477863052402935088313662707311868336436) (20589049499956342928301694819615600337150244406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20589049499956342928301694819615600337150244406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (144123346499694400498111863737309202360051710848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20589049499956342928301694819615600337150244406875 + (8253262477863052402935088313662707311868336436 : Int) * 7) * (144123346499694400498111863737309202360051710848125 : Int) = (20646822337301384295122240437811239288333322761927 : Int) * 7 * 20589049499956342928301694819615600337150244406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH4)) = N3.frac (20646822337301384295122240437811239288333322761927) (144123346499694400498111863737309202360051710848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144123346499694400498111863737309202360051710848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144123346499694400498111863737309202360051710848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20646822337301384295122240437811239288333322761927 : Int) * 144123346499694400498111863737309202360051710848125 = (20646822337301384295122240437811239288333322761927 : Int) * 144123346499694400498111863737309202360051710848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH4)) = q11EdgeS003G025082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 3 2 q11EdgeS003G025082P00LogH4 q11EdgeS003G025082P00LogH3 q11EdgeS003G025082P00LogH4_exact hBridge32
theorem q11EdgeS003G025082P00LogH2_exact : hsum (q11EdgeS003G025082P00LogY ^ 2) 2 4 = q11EdgeS003G025082P00LogH2 := by
  have hBridge1 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt2 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge6 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge8 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogH2 = N3.frac (39536998587913605593531097782018341659517328557243846778583325997266489312) (197176949784701824525427198660253034173494017085272393420558384359860203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P00LogH3 = N3.frac (20646822337301384295122240437811239288333322761927) (144123346499694400498111863737309202360051710848125) := rfl
  have hInt19 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144123346499694400498111863737309202360051710848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197176949784701824525427198660253034173494017085272393420558384359860203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4921272112157928833881 : Int) * (20646822337301384295122240437811239288333322761927 : Int) * (197176949784701824525427198660253034173494017085272393420558384359860203125 : Int) = (101608630973240688445658049967734824818525140189368094471649125294448687 : Int) * 1368112485405825065403225 * 144123346499694400498111863737309202360051710848125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH3) = N3.frac (101608630973240688445658049967734824818525140189368094471649125294448687) (197176949784701824525427198660253034173494017085272393420558384359860203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197176949784701824525427198660253034173494017085272393420558384359860203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197176949784701824525427198660253034173494017085272393420558384359860203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197176949784701824525427198660253034173494017085272393420558384359860203125 + (101608630973240688445658049967734824818525140189368094471649125294448687 : Int) * 5) * (197176949784701824525427198660253034173494017085272393420558384359860203125 : Int) = (39536998587913605593531097782018341659517328557243846778583325997266489312 : Int) * 5 * 197176949784701824525427198660253034173494017085272393420558384359860203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH3)) = N3.frac (39536998587913605593531097782018341659517328557243846778583325997266489312) (197176949784701824525427198660253034173494017085272393420558384359860203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197176949784701824525427198660253034173494017085272393420558384359860203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197176949784701824525427198660253034173494017085272393420558384359860203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39536998587913605593531097782018341659517328557243846778583325997266489312 : Int) * 197176949784701824525427198660253034173494017085272393420558384359860203125 = (39536998587913605593531097782018341659517328557243846778583325997266489312 : Int) * 197176949784701824525427198660253034173494017085272393420558384359860203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH3)) = q11EdgeS003G025082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 2 3 q11EdgeS003G025082P00LogH3 q11EdgeS003G025082P00LogH2 q11EdgeS003G025082P00LogH3_exact hBridge32
theorem q11EdgeS003G025082P00LogH1_exact : hsum (q11EdgeS003G025082P00LogY ^ 2) 1 5 = q11EdgeS003G025082P00LogH1 := by
  have hBridge1 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt2 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge6 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge8 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogH1 = N3.frac (90114654606778452198855349060596195630104395549588490196061629673964361883859370595868295753339247) (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P00LogH2 = N3.frac (39536998587913605593531097782018341659517328557243846778583325997266489312) (197176949784701824525427198660253034173494017085272393420558384359860203125) := rfl
  have hInt19 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197176949784701824525427198660253034173494017085272393420558384359860203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4921272112157928833881 : Int) * (39536998587913605593531097782018341659517328557243846778583325997266489312 : Int) * (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 : Int) = (194572328549126639554955738511552445031294370638346352779401021975656465163230434994642909979872 : Int) * 1368112485405825065403225 * 197176949784701824525427198660253034173494017085272393420558384359860203125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH2) = N3.frac (194572328549126639554955738511552445031294370638346352779401021975656465163230434994642909979872) (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 + (194572328549126639554955738511552445031294370638346352779401021975656465163230434994642909979872 : Int) * 3) * (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 : Int) = (90114654606778452198855349060596195630104395549588490196061629673964361883859370595868295753339247 : Int) * 3 * 269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH2)) = N3.frac (90114654606778452198855349060596195630104395549588490196061629673964361883859370595868295753339247) (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90114654606778452198855349060596195630104395549588490196061629673964361883859370595868295753339247 : Int) * 269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 = (90114654606778452198855349060596195630104395549588490196061629673964361883859370595868295753339247 : Int) * 269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH2)) = q11EdgeS003G025082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 1 4 q11EdgeS003G025082P00LogH2 q11EdgeS003G025082P00LogH1 q11EdgeS003G025082P00LogH2_exact hBridge32
theorem q11EdgeS003G025082P00LogH0_exact : hsum (q11EdgeS003G025082P00LogY ^ 2) 0 6 = q11EdgeS003G025082P00LogH0 := by
  have hBridge1 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt2 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge6 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge8 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082P00LogH0 = N3.frac (369505840497306904612589185341216490305382296337364062730706763518469835789507122099564525664205242620027883892184377580732) (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082P00LogH1 = N3.frac (90114654606778452198855349060596195630104395549588490196061629673964361883859370595868295753339247) (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125) := rfl
  have hInt19 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4921272112157928833881 : Int) * (90114654606778452198855349060596195630104395549588490196061629673964361883859370595868295753339247 : Int) * (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 : Int) = (443478736613082825286389513207820781247868195449294085085502386713835880854130561341989661069876567201163355690500627607 : Int) * 1368112485405825065403225 * 269760246834687976677901179966253929555219303536850431529846685955966116256088420482620958530078125 := rfl
  have hBridge23 : ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH1) = N3.frac (443478736613082825286389513207820781247868195449294085085502386713835880854130561341989661069876567201163355690500627607) (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 + (443478736613082825286389513207820781247868195449294085085502386713835880854130561341989661069876567201163355690500627607 : Int) * 1) * (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 : Int) = (369505840497306904612589185341216490305382296337364062730706763518469835789507122099564525664205242620027883892184377580732 : Int) * 1 * 369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH1)) = N3.frac (369505840497306904612589185341216490305382296337364062730706763518469835789507122099564525664205242620027883892184377580732) (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (369505840497306904612589185341216490305382296337364062730706763518469835789507122099564525664205242620027883892184377580732 : Int) * 369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 = (369505840497306904612589185341216490305382296337364062730706763518469835789507122099564525664205242620027883892184377580732 : Int) * 369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082P00LogY ^ 2) * q11EdgeS003G025082P00LogH1)) = q11EdgeS003G025082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 0 5 q11EdgeS003G025082P00LogH1 q11EdgeS003G025082P00LogH0 q11EdgeS003G025082P00LogH1_exact hBridge32
theorem q11EdgeS003G025082P00LogP0_exact : (q11EdgeS003G025082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P00LogP0 := by
  have hBridge1 : q11EdgeS003G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082P00LogP1_exact : (q11EdgeS003G025082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P00LogP1 := by
  have hBridge1 : q11EdgeS003G025082P00LogP1 = N3.frac (4921272112157928833881) (1368112485405825065403225) := rfl
  have hBridge2 : q11EdgeS003G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt4 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge8 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge10 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4921272112157928833881 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1 * 1368112485405825065403225 := rfl
  have hBridge15 : (q11EdgeS003G025082P00LogP0 * (q11EdgeS003G025082P00LogY ^ 2)) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4921272112157928833881 : Int) * 1368112485405825065403225 = (4921272112157928833881 : Int) * 1368112485405825065403225 := rfl
  have hBridge19 : (q11EdgeS003G025082P00LogP0 * (q11EdgeS003G025082P00LogY ^ 2)) = q11EdgeS003G025082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 0 q11EdgeS003G025082P00LogP0 q11EdgeS003G025082P00LogP1 q11EdgeS003G025082P00LogP0_exact hBridge19
theorem q11EdgeS003G025082P00LogP2_exact : (q11EdgeS003G025082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P00LogP2 := by
  have hBridge1 : q11EdgeS003G025082P00LogP2 = N3.frac (24218919201903362075743433569915012493522161) (1871731772723303902572881347237781848831840400625) := rfl
  have hBridge2 : q11EdgeS003G025082P00LogP1 = N3.frac (4921272112157928833881) (1368112485405825065403225) := rfl
  have hBridge3 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt4 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge8 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge10 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge9.trans hBridge8
  have hInt11 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1871731772723303902572881347237781848831840400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4921272112157928833881 : Int) * (4921272112157928833881 : Int) * (1871731772723303902572881347237781848831840400625 : Int) = (24218919201903362075743433569915012493522161 : Int) * 1368112485405825065403225 * 1368112485405825065403225 := rfl
  have hBridge15 : (q11EdgeS003G025082P00LogP1 * (q11EdgeS003G025082P00LogY ^ 2)) = N3.frac (24218919201903362075743433569915012493522161) (1871731772723303902572881347237781848831840400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1871731772723303902572881347237781848831840400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1871731772723303902572881347237781848831840400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24218919201903362075743433569915012493522161 : Int) * 1871731772723303902572881347237781848831840400625 = (24218919201903362075743433569915012493522161 : Int) * 1871731772723303902572881347237781848831840400625 := rfl
  have hBridge19 : (q11EdgeS003G025082P00LogP1 * (q11EdgeS003G025082P00LogY ^ 2)) = q11EdgeS003G025082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 1 q11EdgeS003G025082P00LogP1 q11EdgeS003G025082P00LogP2 q11EdgeS003G025082P00LogP1_exact hBridge19
theorem q11EdgeS003G025082P00LogP3_exact : (q11EdgeS003G025082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P00LogP3 := by
  have hBridge1 : q11EdgeS003G025082P00LogP3 = N3.frac (119187891654933178769809348463022833254341858390651532953161136841) (2560739607593530188641911670912377067188233988120420693773485511167015625) := rfl
  have hBridge2 : q11EdgeS003G025082P00LogP2 = N3.frac (24218919201903362075743433569915012493522161) (1871731772723303902572881347237781848831840400625) := rfl
  have hBridge3 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt4 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge8 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge10 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge9.trans hBridge8
  have hInt11 : (1871731772723303902572881347237781848831840400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2560739607593530188641911670912377067188233988120420693773485511167015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24218919201903362075743433569915012493522161 : Int) * (4921272112157928833881 : Int) * (2560739607593530188641911670912377067188233988120420693773485511167015625 : Int) = (119187891654933178769809348463022833254341858390651532953161136841 : Int) * 1871731772723303902572881347237781848831840400625 * 1368112485405825065403225 := rfl
  have hBridge15 : (q11EdgeS003G025082P00LogP2 * (q11EdgeS003G025082P00LogY ^ 2)) = N3.frac (119187891654933178769809348463022833254341858390651532953161136841) (2560739607593530188641911670912377067188233988120420693773485511167015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2560739607593530188641911670912377067188233988120420693773485511167015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2560739607593530188641911670912377067188233988120420693773485511167015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119187891654933178769809348463022833254341858390651532953161136841 : Int) * 2560739607593530188641911670912377067188233988120420693773485511167015625 = (119187891654933178769809348463022833254341858390651532953161136841 : Int) * 2560739607593530188641911670912377067188233988120420693773485511167015625 := rfl
  have hBridge19 : (q11EdgeS003G025082P00LogP2 * (q11EdgeS003G025082P00LogY ^ 2)) = q11EdgeS003G025082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 2 q11EdgeS003G025082P00LogP2 q11EdgeS003G025082P00LogP3 q11EdgeS003G025082P00LogP2_exact hBridge19
theorem q11EdgeS003G025082P00LogP4_exact : (q11EdgeS003G025082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P00LogP4 := by
  have hBridge1 : q11EdgeS003G025082P00LogP4 = N3.frac (586556047308323384645171782312056829045276366316301508608202936928946860725987398109921) (3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625) := rfl
  have hBridge2 : q11EdgeS003G025082P00LogP3 = N3.frac (119187891654933178769809348463022833254341858390651532953161136841) (2560739607593530188641911670912377067188233988120420693773485511167015625) := rfl
  have hBridge3 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt4 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge8 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge10 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge9.trans hBridge8
  have hInt11 : (2560739607593530188641911670912377067188233988120420693773485511167015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119187891654933178769809348463022833254341858390651532953161136841 : Int) * (4921272112157928833881 : Int) * (3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625 : Int) = (586556047308323384645171782312056829045276366316301508608202936928946860725987398109921 : Int) * 2560739607593530188641911670912377067188233988120420693773485511167015625 * 1368112485405825065403225 := rfl
  have hBridge15 : (q11EdgeS003G025082P00LogP3 * (q11EdgeS003G025082P00LogY ^ 2)) = N3.frac (586556047308323384645171782312056829045276366316301508608202936928946860725987398109921) (3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (586556047308323384645171782312056829045276366316301508608202936928946860725987398109921 : Int) * 3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625 = (586556047308323384645171782312056829045276366316301508608202936928946860725987398109921 : Int) * 3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625 := rfl
  have hBridge19 : (q11EdgeS003G025082P00LogP3 * (q11EdgeS003G025082P00LogY ^ 2)) = q11EdgeS003G025082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 3 q11EdgeS003G025082P00LogP3 q11EdgeS003G025082P00LogP4 q11EdgeS003G025082P00LogP3_exact hBridge19
theorem q11EdgeS003G025082P00LogP5_exact : (q11EdgeS003G025082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P00LogP5 := by
  have hBridge1 : q11EdgeS003G025082P00LogP5 = N3.frac (2886601917836038650888985088743915154677139683942833852380779532800215684360937825049666634678953126987033401) (4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625) := rfl
  have hBridge2 : q11EdgeS003G025082P00LogP4 = N3.frac (586556047308323384645171782312056829045276366316301508608202936928946860725987398109921) (3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625) := rfl
  have hBridge3 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt4 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge8 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge10 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge9.trans hBridge8
  have hInt11 : (3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (586556047308323384645171782312056829045276366316301508608202936928946860725987398109921 : Int) * (4921272112157928833881 : Int) * (4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625 : Int) = (2886601917836038650888985088743915154677139683942833852380779532800215684360937825049666634678953126987033401 : Int) * 3503379829021921775037677661899401682535315630348706902985021895532027483845304162111960500390625 * 1368112485405825065403225 := rfl
  have hBridge15 : (q11EdgeS003G025082P00LogP4 * (q11EdgeS003G025082P00LogY ^ 2)) = N3.frac (2886601917836038650888985088743915154677139683942833852380779532800215684360937825049666634678953126987033401) (4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2886601917836038650888985088743915154677139683942833852380779532800215684360937825049666634678953126987033401 : Int) * 4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625 = (2886601917836038650888985088743915154677139683942833852380779532800215684360937825049666634678953126987033401 : Int) * 4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625 := rfl
  have hBridge19 : (q11EdgeS003G025082P00LogP4 * (q11EdgeS003G025082P00LogY ^ 2)) = q11EdgeS003G025082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 4 q11EdgeS003G025082P00LogP4 q11EdgeS003G025082P00LogP5 q11EdgeS003G025082P00LogP4_exact hBridge19
theorem q11EdgeS003G025082P00LogP6_exact : (q11EdgeS003G025082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P00LogP6 := by
  have hBridge1 : q11EdgeS003G025082P00LogP6 = N3.frac (14205753517148090075936570084310616639459697709928926853304695770163118122223367914159268703560062339719122764112733608027527459281) (6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625) := rfl
  have hBridge2 : q11EdgeS003G025082P00LogP5 = N3.frac (2886601917836038650888985088743915154677139683942833852380779532800215684360937825049666634678953126987033401) (4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625) := rfl
  have hBridge3 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hInt4 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge8 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge10 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge9.trans hBridge8
  have hInt11 : (4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2886601917836038650888985088743915154677139683942833852380779532800215684360937825049666634678953126987033401 : Int) * (4921272112157928833881 : Int) * (6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625 : Int) = (14205753517148090075936570084310616639459697709928926853304695770163118122223367914159268703560062339719122764112733608027527459281 : Int) * 4793017685203815867367568776987125578235512053791100891501574819892935063748740149847045922118641117569178188785634765625 * 1368112485405825065403225 := rfl
  have hBridge15 : (q11EdgeS003G025082P00LogP5 * (q11EdgeS003G025082P00LogY ^ 2)) = N3.frac (14205753517148090075936570084310616639459697709928926853304695770163118122223367914159268703560062339719122764112733608027527459281) (6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14205753517148090075936570084310616639459697709928926853304695770163118122223367914159268703560062339719122764112733608027527459281 : Int) * 6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625 = (14205753517148090075936570084310616639459697709928926853304695770163118122223367914159268703560062339719122764112733608027527459281 : Int) * 6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625 := rfl
  have hBridge19 : (q11EdgeS003G025082P00LogP5 * (q11EdgeS003G025082P00LogY ^ 2)) = q11EdgeS003G025082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00LogY ^ 2) 5 q11EdgeS003G025082P00LogP5 q11EdgeS003G025082P00LogP6 q11EdgeS003G025082P00LogP5_exact hBridge19
def q11EdgeS003G025082P00LogPositive : QI := ⟨((1656293958249 : Rat) / 1099511627776), ((1656293958251 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P00LogPositive_exact : logPos q11EdgeS003G025082P00LogArgument q11EdgeS003G025082P00LogK = q11EdgeS003G025082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082P00LogArgument q11EdgeS003G025082P00LogK q11EdgeS003G025082P00LogDown q11EdgeS003G025082P00LogUp q11EdgeS003G025082P00LogY q11EdgeS003G025082P00LogH0 q11EdgeS003G025082P00LogP6 q11EdgeS003G025082P00LogPositive
    q11EdgeS003G025082P00LogDown_exact q11EdgeS003G025082P00LogUp_exact q11EdgeS003G025082P00LogY_exact q11EdgeS003G025082P00LogH0_exact q11EdgeS003G025082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P00LogDown = N3.frac (619907592997) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082P00LogUp = N3.frac (1239815185995) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P00LogY = N3.frac (70151779109) (1169663406885) := rfl
  have hBridge7 : q11EdgeS003G025082P00LogH0 = N3.frac (369505840497306904612589185341216490305382296337364062730706763518469835789507122099564525664205242620027883892184377580732) (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125) := rfl
  have hBridge8 : q11EdgeS003G025082P00LogP6 = N3.frac (14205753517148090075936570084310616639459697709928926853304695770163118122223367914159268703560062339719122764112733608027527459281) (6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (619907592997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619907592996 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1169663406885 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1169663406884 rfl
  have hInt15 : (0 : Int) * 1169663406885 ≤ (70151779109 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70151779109 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G025082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70151779109 : Int) * (369505840497306904612589185341216490305382296337364062730706763518469835789507122099564525664205242620027883892184377580732 : Int) * (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 : Int) = (25921492102052460681762889750619280021251418806457943471999360225799995561985006249510942909487687688319948530225217627544163078527788 : Int) * 1169663406885 * 369062361760693821787302795828008669524134428141914768645621261131755999908652991538222536003135366052826720536493876953125 := rfl
  have hBridge21 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0) = N3.frac (25921492102052460681762889750619280021251418806457943471999360225799995561985006249510942909487687688319948530225217627544163078527788) (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (25921492102052460681762889750619280021251418806457943471999360225799995561985006249510942909487687688319948530225217627544163078527788 : Int) * (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 : Int) = (51842984204104921363525779501238560042502837612915886943998720451599991123970012499021885818975375376639897060450435255088326157055576 : Int) * 1 * 431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) = N3.frac (51842984204104921363525779501238560042502837612915886943998720451599991123970012499021885818975375376639897060450435255088326157055576) (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7669936013910647623601427303595813949070505065862250782884328775579069222686319378628394523774290877078917608124730524596989597314925613307298895040283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70151779109 : Int) * (14205753517148090075936570084310616639459697709928926853304695770163118122223367914159268703560062339719122764112733608027527459281 : Int) * (7669936013910647623601427303595813949070505065862250782884328775579069222686319378628394523774290877078917608124730524596989597314925613307298895040283203125 : Int) = (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629 : Int) * 1169663406885 * 6557387337898266973363327596631050818778906973210819687380006271862252029870058474064454722478723462504603092462787356593955703124112968994140625 := rfl
  have hBridge31 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) = N3.frac (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629) (7669936013910647623601427303595813949070505065862250782884328775579069222686319378628394523774290877078917608124730524596989597314925613307298895040283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1169663406885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (70151779109 : Int) * (70151779109 : Int) * (1368112485405825065403225 : Int) = (4921272112157928833881 : Int) * 1169663406885 * 1169663406885 := rfl
  have hBridge36 : (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) = N3.frac (4921272112157928833881) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G025082P00LogY ^ 2) = (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogY) := pow_two q11EdgeS003G025082P00LogY
  have hBridge38 : (q11EdgeS003G025082P00LogY ^ 2) = N3.frac (4921272112157928833881) (1368112485405825065403225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1368112485405825065403225 - (4921272112157928833881 : Int) * 1) * (1368112485405825065403225 : Int) = (1363191213293667136569344 : Int) * 1 * 1368112485405825065403225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2)) = N3.frac (1363191213293667136569344) (1368112485405825065403225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7669936013910647623601427303595813949070505065862250782884328775579069222686319378628394523774290877078917608124730524596989597314925613307298895040283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1368112485405825065403225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7642346292590256619493893601263189947495811971986398815794000093109575953271987510537208915997579548534757235047921648833286707830594131045279334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1363191213293667136569344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629 : Int) * 1368112485405825065403225 * (7642346292590256619493893601263189947495811971986398815794000093109575953271987510537208915997579548534757235047921648833286707830594131045279334400000000000 : Int) = (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629 : Int) * 7669936013910647623601427303595813949070505065862250782884328775579069222686319378628394523774290877078917608124730524596989597314925613307298895040283203125 * (1363191213293667136569344 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))) = N3.frac (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629) (7642346292590256619493893601263189947495811971986398815794000093109575953271987510537208915997579548534757235047921648833286707830594131045279334400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7642346292590256619493893601263189947495811971986398815794000093109575953271987510537208915997579548534757235047921648833286707830594131045279334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629 : Int) * (3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000 : Int) = (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629 : Int) * 1 * 7642346292590256619493893601263189947495811971986398815794000093109575953271987510537208915997579548534757235047921648833286707830594131045279334400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2)))) = N3.frac (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629) (3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G025082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G025082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G025082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G025082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1239815185995 : Int) * 549755813888 - (619907592997 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G025082P00LogUp - q11EdgeS003G025082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1239815185994 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (619907592997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1239815185994 : Int) = (1 : Int) * 1099511627776 * (619907592997 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G025082P00LogUp - q11EdgeS003G025082P00LogDown) / q11EdgeS003G025082P00LogDown) = N3.frac (1) (1239815185994) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (181960626014053729035568895268171189226090761237771400376047621264513713173142559774695450380894751155589457977331467829363969234061765024887603200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((51842984204104921363525779501238560042502837612915886943998720451599991123970012499021885818975375376639897060450435255088326157055576 : Int) * 3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000 - (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629 : Int) * 431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625) * (181960626014053729035568895268171189226090761237771400376047621264513713173142559774695450380894751155589457977331467829363969234061765024887603200000000000 : Int) = (21852783097698841863072230051239405905955442702314641412906568912190025625475080308840801713430526553312494100896284148253471490666809363363631375311247967 : Int) * 431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 * 3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) = N3.frac (21852783097698841863072230051239405905955442702314641412906568912190025625475080308840801713430526553312494100896284148253471490666809363363631375311247967) (181960626014053729035568895268171189226090761237771400376047621264513713173142559774695450380894751155589457977331467829363969234061765024887603200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G025082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (181960626014053729035568895268171189226090761237771400376047621264513713173142559774695450380894751155589457977331467829363969234061765024887603200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1776959238418493447612977492853234269786042590212611331797340051411266730206470310299760257625925304253803300559877615521132512051384424071168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21852783097698841863072230051239405905955442702314641412906568912190025625475080308840801713430526553312494100896284148253471490666809363363631375311247967 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 181960626014053729035568895268171189226090761237771400376047621264513713173142559774695450380894751155589457977331467829363969234061765024887603200000000000) * (1776959238418493447612977492853234269786042590212611331797340051411266730206470310299760257625925304253803300559877615521132512051384424071168000000000000000000000 : Int) = (2676794657097918019847170882260785323864177708400393055319738464304298879189748381347790765124133743895060605982259966434595311312774729796548265141492923104912487 : Int) * 181960626014053729035568895268171189226090761237771400376047621264513713173142559774695450380894751155589457977331467829363969234061765024887603200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) + ((q11EdgeS003G025082P00LogK : Rat) * L2.lo)) = N3.frac (2676794657097918019847170882260785323864177708400393055319738464304298879189748381347790765124133743895060605982259966434595311312774729796548265141492923104912487) (1776959238418493447612977492853234269786042590212611331797340051411266730206470310299760257625925304253803300559877615521132512051384424071168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((51842984204104921363525779501238560042502837612915886943998720451599991123970012499021885818975375376639897060450435255088326157055576 : Int) * 3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000 + (996558882811872658648337300849655885034956606854847232702449464340929695408888569872139091537122295170245617251290000444507695514912703960629 : Int) * 431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625) * (764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000 : Int) = (91781689010335534448456490964268964139933199212075507916850331370091188606781073669009530751836160379549090072682461520911480776800777129205457741388825713 : Int) * 431678739410037482673107628003274184900915146951193248561333941532759953715694806873844448158711883299180876827277223089934170947265625 * 3821173146295128309746946800631594973747905985993199407897000046554787976635993755268604457998789774267378617523960824416643353915297065522639667200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) = N3.frac (91781689010335534448456490964268964139933199212075507916850331370091188606781073669009530751836160379549090072682461520911480776800777129205457741388825713) (764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1239815185994 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((91781689010335534448456490964268964139933199212075507916850331370091188606781073669009530751836160379549090072682461520911480776800777129205457741388825713 : Int) * 1239815185994 + (1 : Int) * 764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000) * (764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000 : Int) = (91781689010951944569813662437628810846123228146748293390222228425092764778506531992567725578621472928995850785411912059986559397524962340554695501388825713 : Int) * 764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000 * 1239815185994 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) + ((q11EdgeS003G025082P00LogUp - q11EdgeS003G025082P00LogDown) / q11EdgeS003G025082P00LogDown)) = N3.frac (91781689010951944569813662437628810846123228146748293390222228425092764778506531992567725578621472928995850785411912059986559397524962340554695501388825713) (764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G025082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (37316144006788362399872527349917919665506894394464837967744141079636601334335876516294965410144431389329869311757429925943782753079072905494528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((91781689010951944569813662437628810846123228146748293390222228425092764778506531992567725578621472928995850785411912059986559397524962340554695501388825713 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000) * (37316144006788362399872527349917919665506894394464837967744141079636601334335876516294965410144431389329869311757429925943782753079072905494528000000000000000000000 : Int) = (56212687799086396031362793873225581516236069157525414193233736333802968695146336843950982706906987279373949353793818403868148538727153473393241159116258762049307533 : Int) * 764234629259025661949389360126318994749581197198639881579400009310957595327198751053720891599757954853475723504792164883328670783059413104527933440000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) + ((q11EdgeS003G025082P00LogUp - q11EdgeS003G025082P00LogDown) / q11EdgeS003G025082P00LogDown)) + ((q11EdgeS003G025082P00LogK : Rat) * L2.hi)) = N3.frac (56212687799086396031362793873225581516236069157525414193233736333802968695146336843950982706906987279373949353793818403868148538727153473393241159116258762049307533) (37316144006788362399872527349917919665506894394464837967744141079636601334335876516294965410144431389329869311757429925943782753079072905494528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1776959238418493447612977492853234269786042590212611331797340051411266730206470310299760257625925304253803300559877615521132512051384424071168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1656293958249 : Int) * 1776959238418493447612977492853234269786042590212611331797340051411266730206470310299760257625925304253803300559877615521132512051384424071168000000000000000000000 ≤ (2676794657097918019847170882260785323864177708400393055319738464304298879189748381347790765124133743895060605982259966434595311312774729796548265141492923104912487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536571112596519244554616848373742422506948191603825788390000883534331470281430124112973708245683412747285427192686488494207996621310315206890841866728603398438912 rfl
  have hInt114 : (2676794657097918019847170882260785323864177708400393055319738464304298879189748381347790765124133743895060605982259966434595311312774729796548265141492923104912487 : Int) * 1099511627776 < ((1656293958249 : Int)+1) * 1776959238418493447612977492853234269786042590212611331797340051411266730206470310299760257625925304253803300559877615521132512051384424071168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1240388125821974203058360644479491847279094398608785543407339167876935259925040186186786549380241891506517873367191127026924515430074108864277158133271396601561087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) + ((q11EdgeS003G025082P00LogK : Rat) * L2.lo))) = N3.frac (1656293958249) 1099511627776 := root129_rdn_cert (1656293958249 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (37316144006788362399872527349917919665506894394464837967744141079636601334335876516294965410144431389329869311757429925943782753079072905494528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1656293958251 : Int)-1) * 37316144006788362399872527349917919665506894394464837967744141079636601334335876516294965410144431389329869311757429925943782753079072905494528000000000000000000000 < (56212687799086396031362793873225581516236069157525414193233736333802968695146336843950982706906987279373949353793818403868148538727153473393241159116258762049307533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7066516780754219326484941172968462801573751651209989580361706837118983658738611511173331743860666873707718435181871619828252779714938180982693088056779182448836607 rfl
  have hInt118 : (56212687799086396031362793873225581516236069157525414193233736333802968695146336843950982706906987279373949353793818403868148538727153473393241159116258762049307533 : Int) * 1099511627776 ≤ (1656293958251 : Int) * 37316144006788362399872527349917919665506894394464837967744141079636601334335876516294965410144431389329869311757429925943782753079072905494528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30249627226034143073387586176949456863933142743254848387382434242517617675597265005121633666283764515622150876575558306115529973364134724511834911943220817551163392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) + ((q11EdgeS003G025082P00LogUp - q11EdgeS003G025082P00LogDown) / q11EdgeS003G025082P00LogDown)) + ((q11EdgeS003G025082P00LogK : Rat) * L2.hi))) = N3.frac (1656293958251) 1099511627776 := root129_rup_cert (1656293958251 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G025082P00LogPositive.lo = N3.frac (1656293958249) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G025082P00LogPositive.hi = N3.frac (1656293958251) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1656293958249 : Int) * 1099511627776 = (1656293958249 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) + ((q11EdgeS003G025082P00LogK : Rat) * L2.lo))) = q11EdgeS003G025082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1656293958251 : Int) * 1099511627776 = (1656293958251 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G025082P00LogY * q11EdgeS003G025082P00LogP6) / ((1 : Rat) - (q11EdgeS003G025082P00LogY ^ 2))))) + ((q11EdgeS003G025082P00LogUp - q11EdgeS003G025082P00LogDown) / q11EdgeS003G025082P00LogDown)) + ((q11EdgeS003G025082P00LogK : Rat) * L2.hi))) = q11EdgeS003G025082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G025082P00LogValue : QI := ⟨((1656293958249 : Rat) / 1099511627776), ((1656293958251 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082P00LogValue_exact : logI q11EdgeS003G025082P00LogArgument = q11EdgeS003G025082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082P00LogArgument q11EdgeS003G025082P00LogK q11EdgeS003G025082P00LogPositive q11EdgeS003G025082P00LogValue q11EdgeS003G025082P00LogK_exact q11EdgeS003G025082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P00LogArgument = N3.frac (118442871294077451386231767689079413926753521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (118442871294077451386231767689079413926753521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118442871294077451386231767689079413926753520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P00LogPositive.lo = N3.frac (1656293958249) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082P00LogPositive.hi = N3.frac (1656293958251) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082P00LogValue.lo = N3.frac (1656293958249) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082P00LogValue.hi = N3.frac (1656293958251) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1656293958249 : Int) * 1099511627776 = (1656293958249 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082P00LogPositive.lo = q11EdgeS003G025082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1656293958251 : Int) * 1099511627776 = (1656293958251 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082P00LogPositive.hi = q11EdgeS003G025082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082P00AtanMagnitude : Rat := ((10732201506908981484711 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082P00AtanReduced : Rat := ((1806300669650000000000 : Rat) / 10732201506908981484711)
def q11EdgeS003G025082P00AtanRatio : Rat := ((-3506998828308981484711 : Rat) / 44735106697285925938844)
def q11EdgeS003G025082P00AtanDown : Rat := ((-10774496461 : Rat) / 137438953472)
def q11EdgeS003G025082P00AtanUp : Rat := ((-86195971687 : Rat) / 1099511627776)
def q11EdgeS003G025082P00AtanIndex : Nat := 1
theorem q11EdgeS003G025082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082P00AtanArgument = q11EdgeS003G025082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082P00AtanArgument = N3.frac (10732201506908981484711) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (10732201506908981484711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10732201506908981484711 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082P00AtanMagnitude = N3.frac (10732201506908981484711) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10732201506908981484711 : Int) * 1806300669650000000000 = (10732201506908981484711 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082P00AtanArgument = q11EdgeS003G025082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082P00AtanMagnitude = q11EdgeS003G025082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G025082P00AtanMagnitude = N3.frac (10732201506908981484711) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (10732201506908981484711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8925900837258981484710 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (10732201506908981484711 : Int) = (1806300669650000000000 : Int) * 1 * (10732201506908981484711 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082P00AtanMagnitude) = N3.frac (1806300669650000000000) (10732201506908981484711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082P00AtanReduced = N3.frac (1806300669650000000000) (10732201506908981484711) := rfl
  have hInt14 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 10732201506908981484711 = (1806300669650000000000 : Int) * 10732201506908981484711 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082P00AtanMagnitude) = q11EdgeS003G025082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082P00AtanIndex_exact : atIdx q11EdgeS003G025082P00AtanReduced = q11EdgeS003G025082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G025082P00AtanReduced = N3.frac (1806300669650000000000) (10732201506908981484711) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10732201506908981484711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10732201506908981484710 rfl
  have hInt12 : (1 : Int) * 10732201506908981484711 ≤ (1806300669650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3718203850291018515289 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10732201506908981484711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10732201506908981484710 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1806300669650000000000 : Int) * 8 < (3 : Int) * 10732201506908981484711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17746199163526944454132 rfl
  have hBridge25 : q11EdgeS003G025082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082P00AtanIndex]
theorem q11EdgeS003G025082P00AtanRatio_exact : (q11EdgeS003G025082P00AtanReduced - (q11EdgeS003G025082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082P00AtanReduced * ((q11EdgeS003G025082P00AtanIndex : Rat) / 4)) = q11EdgeS003G025082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G025082P00AtanReduced = N3.frac (1806300669650000000000) (10732201506908981484711) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42928806027635925938844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 4 - (1 : Int) * 10732201506908981484711) * (42928806027635925938844 : Int) = (-3506998828308981484711 : Int) * 10732201506908981484711 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082P00AtanReduced - ((q11EdgeS003G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3506998828308981484711) (42928806027635925938844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (1 : Int) * (10732201506908981484711 : Int) = (451575167412500000000 : Int) * 10732201506908981484711 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082P00AtanReduced * ((q11EdgeS003G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (451575167412500000000) (10732201506908981484711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10732201506908981484711 + (451575167412500000000 : Int) * 1) * (10732201506908981484711 : Int) = (11183776674321481484711 : Int) * 1 * 10732201506908981484711 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082P00AtanReduced * ((q11EdgeS003G025082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11183776674321481484711) (10732201506908981484711) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42928806027635925938844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10732201506908981484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44735106697285925938844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11183776674321481484711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3506998828308981484711 : Int) * 10732201506908981484711 * (44735106697285925938844 : Int) = (-3506998828308981484711 : Int) * 42928806027635925938844 * (11183776674321481484711 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082P00AtanReduced - ((q11EdgeS003G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P00AtanReduced * ((q11EdgeS003G025082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3506998828308981484711) (44735106697285925938844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082P00AtanRatio = N3.frac (-3506998828308981484711) (44735106697285925938844) := rfl
  have hInt35 : (44735106697285925938844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (44735106697285925938844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3506998828308981484711 : Int) * 44735106697285925938844 = (-3506998828308981484711 : Int) * 44735106697285925938844 := rfl
  have hBridge38 : ((q11EdgeS003G025082P00AtanReduced - ((q11EdgeS003G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082P00AtanReduced * ((q11EdgeS003G025082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082P00AtanDown_exact : rdn q11EdgeS003G025082P00AtanRatio = q11EdgeS003G025082P00AtanDown := by
  have hBridge1 : q11EdgeS003G025082P00AtanRatio = N3.frac (-3506998828308981484711) (44735106697285925938844) := rfl
  have hInt2 : 0 < (44735106697285925938844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-86195971688 : Int) * 44735106697285925938844 ≤ (-3506998828308981484711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16383876930225376515936 rfl
  have hInt4 : (-3506998828308981484711 : Int) * 1099511627776 < ((-86195971688 : Int)+1) * 44735106697285925938844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28351229767060549422907 rfl
  have hBridge5 : (rdn q11EdgeS003G025082P00AtanRatio) = N3.frac (-86195971688) 1099511627776 := root129_rdn_cert (-86195971688 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86195971688 : Int) * 137438953472 = (-10774496461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082P00AtanRatio) = q11EdgeS003G025082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082P00AtanUp_exact : rup q11EdgeS003G025082P00AtanRatio = q11EdgeS003G025082P00AtanUp := by
  have hBridge1 : q11EdgeS003G025082P00AtanRatio = N3.frac (-3506998828308981484711) (44735106697285925938844) := rfl
  have hInt2 : 0 < (44735106697285925938844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-86195971687 : Int)-1) * 44735106697285925938844 < (-3506998828308981484711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16383876930225376515935 rfl
  have hInt4 : (-3506998828308981484711 : Int) * 1099511627776 ≤ (-86195971687 : Int) * 44735106697285925938844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28351229767060549422908 rfl
  have hBridge5 : (rup q11EdgeS003G025082P00AtanRatio) = N3.frac (-86195971687) 1099511627776 := root129_rup_cert (-86195971687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082P00AtanUp = N3.frac (-86195971687) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-86195971687 : Int) * 1099511627776 = (-86195971687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082P00AtanRatio) = q11EdgeS003G025082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082P00AtanH0 : Rat := ((8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G025082P00AtanH1 : Rat := ((146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G025082P00AtanH2 : Rat := ((4650404280115392752029808658815839308193589577634172884429424958189277 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G025082P00AtanH3 : Rat := ((35156378150149777900337281340446062464278381999 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G025082P00AtanH4 : Rat := ((206739317280371475681935 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G025082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082P00AtanP1 : Rat := ((116089773988101524521 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G025082P00AtanP2 : Rat := ((13476835624608493341538270226724364279441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G025082P00AtanP3 : Rat := ((1564522801735595032285764795971932329061222917463207757672761 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G025082P00AtanP4 : Rat := ((181625098452716598860789782448411348678377525862342121930088772056662079135272481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G025082P00AtanP5 : Rat := ((21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G025082P00AtanP6 : Rat := ((2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G025082P00AtanH6_exact : hsum (-q11EdgeS003G025082P00AtanDown ^ 2) 6 0 = q11EdgeS003G025082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge8 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (-116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082P00AtanH5_exact : hsum (-q11EdgeS003G025082P00AtanDown ^ 2) 5 1 = q11EdgeS003G025082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge8 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (-116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-116089773988101524521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH6)) = q11EdgeS003G025082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P00AtanDown ^ 2) 5 0 q11EdgeS003G025082P00AtanH6 q11EdgeS003G025082P00AtanH5 q11EdgeS003G025082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e5fb7f9fa814d6a : q11EdgeS003G025082P00AtanH4 = N3.frac (206739317280371475681935) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanH4_exact : hsum (-q11EdgeS003G025082P00AtanDown ^ 2) 4 2 = q11EdgeS003G025082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge8 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (-116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P00AtanH4 = N3.frac (206739317280371475681935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5e5fb7f9fa814d6a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-116089773988101524521 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-116089773988101524521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH5) = N3.frac (-116089773988101524521) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-116089773988101524521 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206739317280371475681935 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH5)) = N3.frac (206739317280371475681935) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206739317280371475681935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206739317280371475681935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH5)) = q11EdgeS003G025082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P00AtanDown ^ 2) 4 1 q11EdgeS003G025082P00AtanH5 q11EdgeS003G025082P00AtanH4 q11EdgeS003G025082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_053ce364a93402f4 : q11EdgeS003G025082P00AtanH3 = N3.frac (35156378150149777900337281340446062464278381999) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanH3_exact : hsum (-q11EdgeS003G025082P00AtanDown ^ 2) 3 3 = q11EdgeS003G025082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge8 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (-116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P00AtanH3 = N3.frac (35156378150149777900337281340446062464278381999) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_053ce364a93402f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P00AtanH4 = N3.frac (206739317280371475681935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5e5fb7f9fa814d6a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-116089773988101524521 : Int) * (206739317280371475681935 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-24000320617532736550756629061277451599228135 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH4) = N3.frac (-24000320617532736550756629061277451599228135) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-24000320617532736550756629061277451599228135 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35156378150149777900337281340446062464278381999 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH4)) = N3.frac (35156378150149777900337281340446062464278381999) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35156378150149777900337281340446062464278381999 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35156378150149777900337281340446062464278381999 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH4)) = q11EdgeS003G025082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P00AtanDown ^ 2) 3 2 q11EdgeS003G025082P00AtanH4 q11EdgeS003G025082P00AtanH3 q11EdgeS003G025082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a86d63c26af590c : q11EdgeS003G025082P00AtanH2 = N3.frac (4650404280115392752029808658815839308193589577634172884429424958189277) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanH2_exact : hsum (-q11EdgeS003G025082P00AtanDown ^ 2) 2 4 = q11EdgeS003G025082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge8 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (-116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P00AtanH2 = N3.frac (4650404280115392752029808658815839308193589577634172884429424958189277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2a86d63c26af590c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P00AtanH3 = N3.frac (35156378150149777900337281340446062464278381999) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_053ce364a93402f4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-116089773988101524521 : Int) * (35156378150149777900337281340446062464278381999 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4081295993691118479250341002062341202809138714196259584355103497479 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH3) = N3.frac (-4081295993691118479250341002062341202809138714196259584355103497479) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4081295993691118479250341002062341202809138714196259584355103497479 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4650404280115392752029808658815839308193589577634172884429424958189277 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH3)) = N3.frac (4650404280115392752029808658815839308193589577634172884429424958189277) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4650404280115392752029808658815839308193589577634172884429424958189277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4650404280115392752029808658815839308193589577634172884429424958189277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH3)) = q11EdgeS003G025082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P00AtanDown ^ 2) 2 3 q11EdgeS003G025082P00AtanH3 q11EdgeS003G025082P00AtanH2 q11EdgeS003G025082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa3eb407fab6a60b : q11EdgeS003G025082P00AtanH1 = N3.frac (146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanH1_exact : hsum (-q11EdgeS003G025082P00AtanDown ^ 2) 1 5 = q11EdgeS003G025082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge8 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (-116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P00AtanH1 = N3.frac (146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aa3eb407fab6a60b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P00AtanH2 = N3.frac (4650404280115392752029808658815839308193589577634172884429424958189277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2a86d63c26af590c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-116089773988101524521 : Int) * (4650404280115392752029808658815839308193589577634172884429424958189277 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-539864381831895917209988880514692887104528021130960835455869889448322402382312287374761317 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH2) = N3.frac (-539864381831895917209988880514692887104528021130960835455869889448322402382312287374761317) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-539864381831895917209988880514692887104528021130960835455869889448322402382312287374761317 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH2)) = N3.frac (146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH2)) = q11EdgeS003G025082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P00AtanDown ^ 2) 1 4 q11EdgeS003G025082P00AtanH2 q11EdgeS003G025082P00AtanH1 q11EdgeS003G025082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9028202f9af32334 : q11EdgeS003G025082P00AtanH0 = N3.frac (8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanH0_exact : hsum (-q11EdgeS003G025082P00AtanDown ^ 2) 0 6 = q11EdgeS003G025082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge8 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (-116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082P00AtanH0 = N3.frac (8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9028202f9af32334
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082P00AtanH1 = N3.frac (146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aa3eb407fab6a60b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-116089773988101524521 : Int) * (146508670159813818435293434251537293113798346646628812257340518798321077674283556190239236763 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-17008158406150100244872804676087126434540991143612231492717435867680984685969061760964856759526681344231769165523 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH1) = N3.frac (-17008158406150100244872804676087126434540991143612231492717435867680984685969061760964856759526681344231769165523) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-17008158406150100244872804676087126434540991143612231492717435867680984685969061760964856759526681344231769165523 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH1)) = N3.frac (8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082P00AtanDown ^ 2)) * q11EdgeS003G025082P00AtanH1)) = q11EdgeS003G025082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082P00AtanDown ^ 2) 0 5 q11EdgeS003G025082P00AtanH1 q11EdgeS003G025082P00AtanH0 q11EdgeS003G025082P00AtanH1_exact hBridge33
theorem q11EdgeS003G025082P00AtanP0_exact : (q11EdgeS003G025082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a5d5e7569ba83108 : q11EdgeS003G025082P00AtanP1 = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanP1_exact : (q11EdgeS003G025082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G025082P00AtanP1 = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a5d5e7569ba83108
  have hBridge2 : q11EdgeS003G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge10 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (116089773988101524521 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P00AtanP0 * (q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116089773988101524521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (116089773988101524521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P00AtanP0 * (q11EdgeS003G025082P00AtanDown ^ 2)) = q11EdgeS003G025082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00AtanDown ^ 2) 0 q11EdgeS003G025082P00AtanP0 q11EdgeS003G025082P00AtanP1 q11EdgeS003G025082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_68741a1e5c9c7a6a : q11EdgeS003G025082P00AtanP2 = N3.frac (13476835624608493341538270226724364279441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanP2_exact : (q11EdgeS003G025082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G025082P00AtanP2 = N3.frac (13476835624608493341538270226724364279441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_68741a1e5c9c7a6a
  have hBridge2 : q11EdgeS003G025082P00AtanP1 = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a5d5e7569ba83108
  have hBridge3 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge10 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116089773988101524521 : Int) * (116089773988101524521 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (13476835624608493341538270226724364279441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P00AtanP1 * (q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (13476835624608493341538270226724364279441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13476835624608493341538270226724364279441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (13476835624608493341538270226724364279441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P00AtanP1 * (q11EdgeS003G025082P00AtanDown ^ 2)) = q11EdgeS003G025082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00AtanDown ^ 2) 1 q11EdgeS003G025082P00AtanP1 q11EdgeS003G025082P00AtanP2 q11EdgeS003G025082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cf8c2ee3549f466b : q11EdgeS003G025082P00AtanP3 = N3.frac (1564522801735595032285764795971932329061222917463207757672761) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanP3_exact : (q11EdgeS003G025082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G025082P00AtanP3 = N3.frac (1564522801735595032285764795971932329061222917463207757672761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cf8c2ee3549f466b
  have hBridge2 : q11EdgeS003G025082P00AtanP2 = N3.frac (13476835624608493341538270226724364279441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_68741a1e5c9c7a6a
  have hBridge3 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge10 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13476835624608493341538270226724364279441 : Int) * (116089773988101524521 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1564522801735595032285764795971932329061222917463207757672761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P00AtanP2 * (q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (1564522801735595032285764795971932329061222917463207757672761) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1564522801735595032285764795971932329061222917463207757672761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1564522801735595032285764795971932329061222917463207757672761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P00AtanP2 * (q11EdgeS003G025082P00AtanDown ^ 2)) = q11EdgeS003G025082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00AtanDown ^ 2) 2 q11EdgeS003G025082P00AtanP2 q11EdgeS003G025082P00AtanP3 q11EdgeS003G025082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eb155e9eab6abaa6 : q11EdgeS003G025082P00AtanP4 = N3.frac (181625098452716598860789782448411348678377525862342121930088772056662079135272481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanP4_exact : (q11EdgeS003G025082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G025082P00AtanP4 = N3.frac (181625098452716598860789782448411348678377525862342121930088772056662079135272481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_eb155e9eab6abaa6
  have hBridge2 : q11EdgeS003G025082P00AtanP3 = N3.frac (1564522801735595032285764795971932329061222917463207757672761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_cf8c2ee3549f466b
  have hBridge3 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge10 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1564522801735595032285764795971932329061222917463207757672761 : Int) * (116089773988101524521 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (181625098452716598860789782448411348678377525862342121930088772056662079135272481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P00AtanP3 * (q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (181625098452716598860789782448411348678377525862342121930088772056662079135272481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181625098452716598860789782448411348678377525862342121930088772056662079135272481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (181625098452716598860789782448411348678377525862342121930088772056662079135272481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P00AtanP3 * (q11EdgeS003G025082P00AtanDown ^ 2)) = q11EdgeS003G025082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00AtanDown ^ 2) 3 q11EdgeS003G025082P00AtanP3 q11EdgeS003G025082P00AtanP4 q11EdgeS003G025082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_11accc640946654d : q11EdgeS003G025082P00AtanP5 = N3.frac (21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanP5_exact : (q11EdgeS003G025082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G025082P00AtanP5 = N3.frac (21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_11accc640946654d
  have hBridge2 : q11EdgeS003G025082P00AtanP4 = N3.frac (181625098452716598860789782448411348678377525862342121930088772056662079135272481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_eb155e9eab6abaa6
  have hBridge3 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge10 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181625098452716598860789782448411348678377525862342121930088772056662079135272481 : Int) * (116089773988101524521 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P00AtanP4 * (q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P00AtanP4 * (q11EdgeS003G025082P00AtanDown ^ 2)) = q11EdgeS003G025082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00AtanDown ^ 2) 4 q11EdgeS003G025082P00AtanP4 q11EdgeS003G025082P00AtanP5 q11EdgeS003G025082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c4fcb7195cc31f45 : q11EdgeS003G025082P00AtanP6 = N3.frac (2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanP6_exact : (q11EdgeS003G025082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G025082P00AtanP6 = N3.frac (2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c4fcb7195cc31f45
  have hBridge2 : q11EdgeS003G025082P00AtanP5 = N3.frac (21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_11accc640946654d
  have hBridge3 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10774496461 : Int) * (-10774496461 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (116089773988101524521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082P00AtanDown ^ 2) = (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanDown) := pow_two q11EdgeS003G025082P00AtanDown
  have hBridge10 : (q11EdgeS003G025082P00AtanDown ^ 2) = N3.frac (116089773988101524521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21084816629942557867487134013463853566071878649283457996566683280701426554574483600529096860838006601 : Int) * (116089773988101524521 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082P00AtanP5 * (q11EdgeS003G025082P00AtanDown ^ 2)) = N3.frac (2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082P00AtanP5 * (q11EdgeS003G025082P00AtanDown ^ 2)) = q11EdgeS003G025082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082P00AtanDown ^ 2) 5 q11EdgeS003G025082P00AtanP5 q11EdgeS003G025082P00AtanP6 q11EdgeS003G025082P00AtanP5_exact hBridge19
def q11EdgeS003G025082P00AtanSeries : QI := ⟨((-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309 : Rat) / (45045 * 2 ^ 481)), ((-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G025082P00AtanShifted : QI := ⟨((4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G025082P00AtanPositive : QI := ⟨((37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779 : Rat) / (4295825958251953125 * 2 ^ 481)), ((37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS003G025082P00AtanValue : QI := ⟨((1543771978097 : Rat) / 1099511627776), ((1543771978099 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d99738774bdcda42 : q11EdgeS003G025082P00AtanSeries.lo = N3.frac (-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad695e5c196ae2a6 : q11EdgeS003G025082P00AtanSeries.hi = N3.frac (-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanSeries_exact : atser q11EdgeS003G025082P00AtanRatio = q11EdgeS003G025082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082P00AtanRatio q11EdgeS003G025082P00AtanDown q11EdgeS003G025082P00AtanUp q11EdgeS003G025082P00AtanH0 q11EdgeS003G025082P00AtanP6 q11EdgeS003G025082P00AtanSeries
    q11EdgeS003G025082P00AtanDown_exact q11EdgeS003G025082P00AtanUp_exact q11EdgeS003G025082P00AtanH0_exact q11EdgeS003G025082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P00AtanDown = N3.frac (-10774496461) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G025082P00AtanUp = N3.frac (-86195971687) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082P00AtanH0 = N3.frac (8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9028202f9af32334
  have hBridge7 : q11EdgeS003G025082P00AtanP6 = N3.frac (2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_c4fcb7195cc31f45
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-10774496461 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10774496460 rfl
  have hBridge11 : q11EdgeS003G025082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-10774496461 : Int) * (8315996692088654005623466669627966940618760801590932000956064097684041789864680032999193381349374240005558635278637 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-89600676928596909281843515730457985988321835406947020013992761236985866561073100684447172303203456153504456136137664105403657 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanH0) = N3.frac (-89600676928596909281843515730457985988321835406947020013992761236985866561073100684447172303203456153504456136137664105403657) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G025082P00AtanDown) = N3.frac (10774496461) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10774496461) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10774496461 : Int) * (2447731597150596002167920393565897522247191942641988946299956172093732022994365269572205186598810546495901277066761363121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (26373075430976974309399006608205490023741038353183824891909996820679022642035159219947035766974728860029564260761200767678750414781 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G025082P00AtanDown) * q11EdgeS003G025082P00AtanP6) = N3.frac (26373075430976974309399006608205490023741038353183824891909996820679022642035159219947035766974728860029564260761200767678750414781) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (26373075430976974309399006608205490023741038353183824891909996820679022642035159219947035766974728860029564260761200767678750414781 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (26373075430976974309399006608205490023741038353183824891909996820679022642035159219947035766974728860029564260761200767678750414781 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G025082P00AtanDown) * q11EdgeS003G025082P00AtanP6) / (13 : Rat)) = N3.frac (26373075430976974309399006608205490023741038353183824891909996820679022642035159219947035766974728860029564260761200767678750414781) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-89600676928596909281843515730457985988321835406947020013992761236985866561073100684447172303203456153504456136137664105403657 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (26373075430976974309399006608205490023741038353183824891909996820679022642035159219947035766974728860029564260761200767678750414781 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanH0) - (((-q11EdgeS003G025082P00AtanDown) * q11EdgeS003G025082P00AtanP6) / (13 : Rat))) = N3.frac (-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-89600676928596909281843515730457985988321835406947020013992761236985866561073100684447172303203456153504456136137664105403657 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (26373075430976974309399006608205490023741038353183824891909996820679022642035159219947035766974728860029564260761200767678750414781 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22002616145641861296138549814725258355319685657170138123293624502004631544878354931307543956308069518050703849164125905496323460273560703055266869979 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanH0) + (((-q11EdgeS003G025082P00AtanDown) * q11EdgeS003G025082P00AtanP6) / (13 : Rat))) = N3.frac (-22002616145641861296138549814725258355319685657170138123293624502004631544878354931307543956308069518050703849164125905496323460273560703055266869979) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-86195971687 : Int) * 137438953472 - (-10774496461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS003G025082P00AtanUp - q11EdgeS003G025082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-22002616145641861296138549814725258355319685657170138123293624502004631544878354931307543956308069518050703849164125905496323460273560703055266869979 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanH0) + (((-q11EdgeS003G025082P00AtanDown) * q11EdgeS003G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P00AtanUp - q11EdgeS003G025082P00AtanDown)) = N3.frac (-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G025082P00AtanSeries.lo = N3.frac (-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d99738774bdcda42
  have hBridge53 : q11EdgeS003G025082P00AtanSeries.hi = N3.frac (-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad695e5c196ae2a6
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanH0) - (((-q11EdgeS003G025082P00AtanDown) * q11EdgeS003G025082P00AtanP6) / (13 : Rat))) = q11EdgeS003G025082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G025082P00AtanDown * q11EdgeS003G025082P00AtanH0) + (((-q11EdgeS003G025082P00AtanDown) * q11EdgeS003G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G025082P00AtanUp - q11EdgeS003G025082P00AtanDown)) = q11EdgeS003G025082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dfc80be3e52179ae : q11EdgeS003G025082P00AtanShifted.lo = N3.frac (4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b71fc1256b09562 : q11EdgeS003G025082P00AtanShifted.hi = N3.frac (4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanShifted_exact : atanS q11EdgeS003G025082P00AtanReduced = q11EdgeS003G025082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082P00AtanReduced q11EdgeS003G025082P00AtanRatio q11EdgeS003G025082P00AtanIndex q11EdgeS003G025082P00AtanSeries q11EdgeS003G025082P00AtanShifted
    q11EdgeS003G025082P00AtanIndex_exact q11EdgeS003G025082P00AtanRatio_exact q11EdgeS003G025082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082P00AtanSeries.lo = N3.frac (-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d99738774bdcda42
  have hBridge9 : q11EdgeS003G025082P00AtanSeries.hi = N3.frac (-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ad695e5c196ae2a6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-22002616145642044061551286485157222490435480521216002648689412065911132481156322236934453259961463751008568984035125910376650535394880716795641302309 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082P00AtanSeries.lo) = N3.frac (4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-22002616145386076527889365342969052957457848436467327380386122611181352435330761988080450132431286112742879788143152875920118304140622686411821970139 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082P00AtanSeries.hi) = N3.frac (4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082P00AtanShifted.lo = N3.frac (4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dfc80be3e52179ae
  have hBridge21 : q11EdgeS003G025082P00AtanShifted.hi = N3.frac (4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b71fc1256b09562
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082P00AtanSeries.lo) = q11EdgeS003G025082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082P00AtanSeries.hi) = q11EdgeS003G025082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_196420bc7fcfa883 : q11EdgeS003G025082P00AtanPositive.lo = N3.frac (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d96197657799d3d1 : q11EdgeS003G025082P00AtanPositive.hi = N3.frac (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082P00AtanPositive_exact : atanP q11EdgeS003G025082P00AtanMagnitude = q11EdgeS003G025082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082P00AtanMagnitude q11EdgeS003G025082P00AtanReduced q11EdgeS003G025082P00AtanShifted q11EdgeS003G025082P00AtanPositive
    q11EdgeS003G025082P00AtanReduced_exact q11EdgeS003G025082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P00AtanMagnitude = N3.frac (10732201506908981484711) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (10732201506908981484711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8925900837258981484710 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082P00AtanShifted.lo = N3.frac (4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dfc80be3e52179ae
  have hBridge24 : q11EdgeS003G025082P00AtanShifted.hi = N3.frac (4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b71fc1256b09562
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4472234077273756058533416522195243605735109690256628039455532667979620602587172666745620178592438848340368539794867713788793649719152817036641826051564873841963541 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P00AtanShifted.hi) = N3.frac (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (4472234077249345092211051925257672555737020064553502279064958034564860532951079226705098308224366051738218009023425966331278901364840580661107658911758683041631723 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P00AtanShifted.lo) = N3.frac (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082P00AtanPositive.lo = N3.frac (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_196420bc7fcfa883
  have hBridge46 : q11EdgeS003G025082P00AtanPositive.hi = N3.frac (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d96197657799d3d1
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082P00AtanShifted.hi) = q11EdgeS003G025082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082P00AtanShifted.lo) = q11EdgeS003G025082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082P00AtanValue_exact : atanI q11EdgeS003G025082P00AtanArgument = q11EdgeS003G025082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082P00AtanArgument q11EdgeS003G025082P00AtanMagnitude q11EdgeS003G025082P00AtanPositive q11EdgeS003G025082P00AtanValue
    q11EdgeS003G025082P00AtanMagnitude_exact q11EdgeS003G025082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P00AtanArgument = N3.frac (10732201506908981484711) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (10732201506908981484711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10732201506908981484711 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082P00AtanPositive.lo = N3.frac (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_196420bc7fcfa883
  have hBridge10 : q11EdgeS003G025082P00AtanPositive.hi = N3.frac (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d96197657799d3d1
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1543771978097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3125449145435860588442971666081226434774417884225318939300992408190112931159761025359543020927240516483834682938265519700028007873322933946702936928423523337109504 rfl
  have hInt13 : (37658057942119220540609893323672887876484491792558289355784698615758150032364824337006357626084509717064880753891075942830824937890962711854220820131184837861772779 : Int) * 1099511627776 < ((1543771978097 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23695527769729825077180511460756156118792629871272351327890079149107568872569552321182660579478451744428946863151624260025133366118364995516081063071576476662890495 rfl
  have hBridge14 : (rdn q11EdgeS003G025082P00AtanPositive.lo) = N3.frac (1543771978097) 1099511627776 := root129_rdn_cert (1543771978097 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1543771978099 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3144613694408269187684088909040979821988947278604750349997099803235501023910451626793685597333541515081698657084016793077674238710276858986081479050480458705928191 rfl
  have hInt17 : (37658057942143631507066362805186287354810698833895602028943108487950398453336873134833367905471229080399742302664546151592903593975724397128380794140949468309418517 : Int) * 1099511627776 ≤ (1543771978099 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23676363220757416477939394217796402731578100476892919917193971754062180779818861719748518003072150745831082889005872986647487135281411070476702520949519541294071808 rfl
  have hBridge18 : (rup q11EdgeS003G025082P00AtanPositive.hi) = N3.frac (1543771978099) 1099511627776 := root129_rup_cert (1543771978099 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082P00AtanValue.lo = N3.frac (1543771978097) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G025082P00AtanValue.hi = N3.frac (1543771978099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1543771978097 : Int) * 1099511627776 = (1543771978097 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082P00AtanPositive.lo) = q11EdgeS003G025082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1543771978099 : Int) * 1099511627776 = (1543771978099 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082P00AtanPositive.hi) = q11EdgeS003G025082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082P00 : EV := ⟨⟨((-3020424621 : Rat) / 137438953472), ((-6040849241 : Rat) / 274877906944)⟩, ⟨((1656293958249 : Rat) / 2199023255552), ((1656293958251 : Rat) / 2199023255552)⟩, ⟨((1543771978097 : Rat) / 1099511627776), ((1543771978099 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G025082P00AtU_exact : edge q11EdgeS003G025082P00U q11EdgeS003G025082Y = q11EdgeS003G025082P00 := by
  refine q11Edge082_exact q11EdgeS003G025082P00U q11EdgeS003G025082Y q11EdgeS003G025082P00LogArgument q11EdgeS003G025082P00AtanArgument q11EdgeS003G025082P00LogValue q11EdgeS003G025082P00AtanValue q11EdgeS003G025082P00
    q11EdgeS003G025082P00LogArgument_exact q11EdgeS003G025082P00AtanArgument_exact q11EdgeS003G025082P00LogValue_exact q11EdgeS003G025082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082P00U = N3.frac (10732201506908981484711) (5124434015719686445000) := rfl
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
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (10732201506908981484711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10732201506908981484711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082P00LogValue.lo = N3.frac (1656293958249) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082P00LogValue.hi = N3.frac (1656293958251) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1656293958249 : Int) * (2199023255552 : Int) = (1656293958249 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.lo) = N3.frac (1656293958249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1656293958251 : Int) * (2199023255552 : Int) = (1656293958251 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.hi) = N3.frac (1656293958251) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082P00AtanValue.lo = N3.frac (1543771978097) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G025082P00AtanValue.hi = N3.frac (1543771978099) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1656293958249 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-542729297303 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.lo) - (1 : Rat)) = N3.frac (-542729297303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10732201506908981484711 : Int) * (-542729297303 : Int) * (11268749572109313630540545392640000 : Int) = (-5824680182358909220776638668034433 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5824680182358909220776638668034433) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (1543771978097 : Int) * (8803710603210401273859801088 : Int) = (4357056809099244113525078125 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082P00AtanValue.lo) = N3.frac (4357056809099244113525078125) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5824680182358909220776638668034433 : Int) * 8803710603210401273859801088 + (4357056809099244113525078125 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-247647466711876755464538668034433 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge57 : ((q11EdgeS003G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P00AtanValue.lo)) = N3.frac (-247647466711876755464538668034433) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1656293958251 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-542729297301 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.hi) - (1 : Rat)) = N3.frac (-542729297301) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10732201506908981484711 : Int) * (-542729297301 : Int) * (11268749572109313630540545392640000 : Int) = (-5824680182337444817762820705065011 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5824680182337444817762820705065011) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (1543771978099 : Int) * (8803710603210401273859801088 : Int) = (4357056809104888803117734375 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082P00AtanValue.hi) = N3.frac (4357056809104888803117734375) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5824680182337444817762820705065011 : Int) * 8803710603210401273859801088 + (4357056809104888803117734375 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (-247647466683187149772120705065011 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge77 : ((q11EdgeS003G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P00AtanValue.hi)) = N3.frac (-247647466683187149772120705065011) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-24163396968 : Int) * 11268749572109313630540545392640000 ≤ (-247647466711876755464538668034433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4879100552052072806149419268308992 rfl
  have hInt80 : (-247647466711876755464538668034433 : Int) * 1099511627776 < ((-24163396968 : Int)+1) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6389649020057240824391126124331007 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P00AtanValue.lo))) = N3.frac (-24163396968) 1099511627776 := root129_rdn_cert (-24163396968 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-24163396964 : Int)-1) * 11268749572109313630540545392640000 < (-247647466683187149772120705065011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2617406890846201960379056824254463 rfl
  have hInt84 : (-247647466683187149772120705065011 : Int) * 1099511627776 ≤ (-24163396964 : Int) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8651342681263111670161488568385536 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P00AtanValue.hi))) = N3.frac (-24163396964) 1099511627776 := root129_rup_cert (-24163396964 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082P00.g.lo = N3.frac (-3020424621) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-24163396968 : Int) * 137438953472 = (-3020424621 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P00AtanValue.lo))) = q11EdgeS003G025082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082P00.g.hi = N3.frac (-6040849241) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-24163396964 : Int) * 274877906944 = (-6040849241 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082P00AtanValue.hi))) = q11EdgeS003G025082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082P00.l.lo = N3.frac (1656293958249) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1656293958249 : Int) * 2199023255552 = (1656293958249 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.lo) = q11EdgeS003G025082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082P00.l.hi = N3.frac (1656293958251) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1656293958251 : Int) * 2199023255552 = (1656293958251 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082P00LogValue.hi) = q11EdgeS003G025082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082P00.a.lo = N3.frac (1543771978097) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1543771978097 : Int) * 1099511627776 = (1543771978097 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G025082P00AtanValue.lo = q11EdgeS003G025082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082P00.a.hi = N3.frac (1543771978099) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1543771978099 : Int) * 1099511627776 = (1543771978099 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G025082P00AtanValue.hi = q11EdgeS003G025082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082P00_exact : edge (q11EdgeS003G025082X - pinnedEdge 0) q11EdgeS003G025082Y = q11EdgeS003G025082P00 := by
  rw [q11EdgeS003G025082P00U_exact]
  exact q11EdgeS003G025082P00AtU_exact

end Li2Lean.P0.Q11Data
end
