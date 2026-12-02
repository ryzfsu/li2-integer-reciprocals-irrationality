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
def q11EdgeS003G025082E0U : Rat := ((12013310010838903095961 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082E0LogArgument : Rat := ((147582339525700244452082802143632950774513521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082E0AtanArgument : Rat := ((12013310010838903095961 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082E0U_exact : q11EdgeS003G025082X = q11EdgeS003G025082E0U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082E0U = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12013310010838903095961 : Int) * 5124434015719686445000 = (12013310010838903095961 : Int) * 5124434015719686445000 := rfl
  have hBridge6 : q11EdgeS003G025082X = q11EdgeS003G025082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G025082E0LogArgument_exact : q11EdgeS003G025082E0U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082E0LogArgument := by
  have hBridge1 : q11EdgeS003G025082E0U = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12013310010838903095961 : Int) * (12013310010838903095961 : Int) * (26259823981464991623302801929116738025000000 : Int) = (144319617416522206020960302143632950774513521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082E0U * q11EdgeS003G025082E0U) = N3.frac (144319617416522206020960302143632950774513521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0U ^ 2) = (q11EdgeS003G025082E0U * q11EdgeS003G025082E0U) := pow_two q11EdgeS003G025082E0U
  have hBridge8 : (q11EdgeS003G025082E0U ^ 2) = N3.frac (144319617416522206020960302143632950774513521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144319617416522206020960302143632950774513521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (147582339525700244452082802143632950774513521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082E0U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (147582339525700244452082802143632950774513521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082E0LogArgument = N3.frac (147582339525700244452082802143632950774513521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147582339525700244452082802143632950774513521 : Int) * 26259823981464991623302801929116738025000000 = (147582339525700244452082802143632950774513521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082E0U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082E0AtanArgument_exact : q11EdgeS003G025082E0U / q11EdgeS003G025082Y = q11EdgeS003G025082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G025082E0U = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12013310010838903095961 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (12013310010838903095961 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082E0U / q11EdgeS003G025082Y) = N3.frac (12013310010838903095961) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082E0AtanArgument = N3.frac (12013310010838903095961) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12013310010838903095961 : Int) * 1806300669650000000000 = (12013310010838903095961 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082E0U / q11EdgeS003G025082Y) = q11EdgeS003G025082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082E0LogK : Int := 3
def q11EdgeS003G025082E0LogDown : Rat := ((386209029993 : Rat) / 549755813888)
def q11EdgeS003G025082E0LogUp : Rat := ((772418059987 : Rat) / 1099511627776)
def q11EdgeS003G025082E0LogY : Rat := ((-163546783895 : Rat) / 935964843881)
theorem q11EdgeS003G025082E0LogK_exact : logRed q11EdgeS003G025082E0LogArgument = q11EdgeS003G025082E0LogK := by
  have hBridge1 : q11EdgeS003G025082E0LogArgument = N3.frac (147582339525700244452082802143632950774513521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3471460677826496017085098902724753699971119 : Int) * 147582339525700244452082802143632950774513521 + (19509890422979355373179640023610412781902279 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082E0LogArgument.num = (147582339525700244452082802143632950774513521 : Int) ∧ q11EdgeS003G025082E0LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (-3471460677826496017085098902724753699971119) (19509890422979355373179640023610412781902279) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 147582339525700244452082802143632950774513521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147582339525700244452082802143632950774513521 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147582339525700244452082802143632950774513521 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (147582339525700244452082802143632950774513521 : Int) * 1 * (105039295925859966493211207716466952100000000 : Int) = (147582339525700244452082802143632950774513521 : Int) * 26259823981464991623302801929116738025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082E0LogArgument / pow2z (2 : Int)) = N3.frac (147582339525700244452082802143632950774513521) (105039295925859966493211207716466952100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (105039295925859966493211207716466952100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105039295925859966493211207716466952099999999 rfl
  have hInt41 : (4 : Int) * 105039295925859966493211207716466952100000000 < (147582339525700244452082802143632950774513521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22589834873660867383403575565031043923540562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G025082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G025082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147582339525700244452082802143632950774513521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G025082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G025082E0LogDown_exact : rdn (q11EdgeS003G025082E0LogArgument / pow2z q11EdgeS003G025082E0LogK) = q11EdgeS003G025082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G025082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogArgument = N3.frac (147582339525700244452082802143632950774513521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210078591851719932986422415432933904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147582339525700244452082802143632950774513521 : Int) * 1 * (210078591851719932986422415432933904200000000 : Int) = (147582339525700244452082802143632950774513521 : Int) * 26259823981464991623302801929116738025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082E0LogArgument / pow2z q11EdgeS003G025082E0LogK) = N3.frac (147582339525700244452082802143632950774513521) (210078591851719932986422415432933904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210078591851719932986422415432933904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (772418059986 : Int) * 210078591851719932986422415432933904200000000 ≤ (147582339525700244452082802143632950774513521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196761548972345611070255286026664068031159296 rfl
  have hInt18 : (147582339525700244452082802143632950774513521 : Int) * 1099511627776 < ((772418059986 : Int)+1) * 210078591851719932986422415432933904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13317042879374321916167129406269836168840703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082E0LogArgument / pow2z q11EdgeS003G025082E0LogK)) = N3.frac (772418059986) 1099511627776 := root129_rdn_cert (772418059986 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082E0LogDown = N3.frac (386209029993) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (772418059986 : Int) * 549755813888 = (386209029993 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082E0LogArgument / pow2z q11EdgeS003G025082E0LogK)) = q11EdgeS003G025082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082E0LogUp_exact : rup (q11EdgeS003G025082E0LogArgument / pow2z q11EdgeS003G025082E0LogK) = q11EdgeS003G025082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G025082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogArgument = N3.frac (147582339525700244452082802143632950774513521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210078591851719932986422415432933904200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147582339525700244452082802143632950774513521 : Int) * 1 * (210078591851719932986422415432933904200000000 : Int) = (147582339525700244452082802143632950774513521 : Int) * 26259823981464991623302801929116738025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082E0LogArgument / pow2z q11EdgeS003G025082E0LogK) = N3.frac (147582339525700244452082802143632950774513521) (210078591851719932986422415432933904200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (210078591851719932986422415432933904200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((772418059987 : Int)-1) * 210078591851719932986422415432933904200000000 < (147582339525700244452082802143632950774513521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196761548972345611070255286026664068031159295 rfl
  have hInt18 : (147582339525700244452082802143632950774513521 : Int) * 1099511627776 ≤ (772418059987 : Int) * 210078591851719932986422415432933904200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13317042879374321916167129406269836168840704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082E0LogArgument / pow2z q11EdgeS003G025082E0LogK)) = N3.frac (772418059987) 1099511627776 := root129_rup_cert (772418059987 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082E0LogUp = N3.frac (772418059987) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (772418059987 : Int) * 1099511627776 = (772418059987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082E0LogArgument / pow2z q11EdgeS003G025082E0LogK)) = q11EdgeS003G025082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082E0LogY_exact : logCoordinate q11EdgeS003G025082E0LogDown = q11EdgeS003G025082E0LogY := by
  have hBridge1 : q11EdgeS003G025082E0LogDown = N3.frac (386209029993) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((386209029993 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-163546783895 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082E0LogDown - (1 : Rat)) = N3.frac (-163546783895) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((386209029993 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (935964843881 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082E0LogDown + (1 : Rat)) = N3.frac (935964843881) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-163546783895 : Int) * 549755813888 * (935964843881 : Int) = (-163546783895 : Int) * 549755813888 * (935964843881 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082E0LogDown - (1 : Rat)) / (q11EdgeS003G025082E0LogDown + (1 : Rat))) = N3.frac (-163546783895) (935964843881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082E0LogDown = ((q11EdgeS003G025082E0LogDown - (1 : Rat)) / (q11EdgeS003G025082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082E0LogDown = N3.frac (-163546783895) (935964843881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt23 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-163546783895 : Int) * 935964843881 = (-163546783895 : Int) * 935964843881 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082E0LogDown = q11EdgeS003G025082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082E0LogH0 : Rat := ((32840939364654728603520933213793349378633600007973265041786108888541329320601089935268079542575825489265855753215703591988 : Rat) / 32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463)
def q11EdgeS003G025082E0LogH1 : Rat := ((12599525743649578809219076406562268463875754654929873374623639594754676333735957429617504095085301 : Rat) / 37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183)
def q11EdgeS003G025082E0LogH2 : Rat := ((43300517078320342651013788189893157457979058432256903710234712654435383328 : Rat) / 211771626347608960829981922909579936393843420404940991400857234298968573515)
def q11EdgeS003G025082E0LogH3 : Rat := ((7074979131313198472765076635241955457050706352589 : Rat) / 48348020196403841647151863501940516187234272245023)
def q11EdgeS003G025082E0LogH4 : Rat := ((897914548499510201536636 : Rat) / 7884271700830662328279449)
def q11EdgeS003G025082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082E0LogP1 : Rat := ((26747550522397831371025 : Rat) / 876030188981184703142161)
def q11EdgeS003G025082E0LogP2 : Rat := ((715431458948224501875613698649871631209550625 : Rat) / 767428892006410184875426404792706606146575749921)
def q11EdgeS003G025082E0LogP3 : Rat := ((19136039093530424924304049322463397726339156933588524954217895640625 : Rat) / 672290877293996701047561660030412496488391810809336480637642013647519281)
def q11EdgeS003G025082E0LogP4 : Rat := ((511842172452785040675517792096956311966951366035895044529433058399884673935550214437890625 : Rat) / 588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241)
def q11EdgeS003G025082E0LogP5 : Rat := ((13690524367174731408289543112434782912144537896681357445480007190496039574653810945079078347595215027052744140625 : Rat) / 515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801)
def q11EdgeS003G025082E0LogP6 : Rat := ((366187992189124726824049057906042440359279090169664928042919167098809499713786096687156398835521251857614066566048735822703379150390625 : Rat) / 451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961)
theorem q11EdgeS003G025082E0LogH6_exact : hsum (q11EdgeS003G025082E0LogY ^ 2) 6 0 = q11EdgeS003G025082E0LogH6 := by
  have hBridge1 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt2 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge6 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge8 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082E0LogH5_exact : hsum (q11EdgeS003G025082E0LogY ^ 2) 5 1 = q11EdgeS003G025082E0LogH5 := by
  have hBridge1 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt2 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge6 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge8 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26747550522397831371025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 876030188981184703142161 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH6)) = q11EdgeS003G025082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 5 0 q11EdgeS003G025082E0LogH6 q11EdgeS003G025082E0LogH5 q11EdgeS003G025082E0LogH6_exact hBridge32
theorem q11EdgeS003G025082E0LogH4_exact : hsum (q11EdgeS003G025082E0LogY ^ 2) 4 2 = q11EdgeS003G025082E0LogH4 := by
  have hBridge1 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt2 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge6 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge8 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogH4 = N3.frac (897914548499510201536636) (7884271700830662328279449) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26747550522397831371025 : Int) * (1 : Int) * (876030188981184703142161 : Int) = (2431595502036166488275 : Int) * 876030188981184703142161 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH5) = N3.frac (2431595502036166488275) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7884271700830662328279449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 876030188981184703142161 + (2431595502036166488275 : Int) * 9) * (7884271700830662328279449 : Int) = (897914548499510201536636 : Int) * 9 * 876030188981184703142161 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH5)) = N3.frac (897914548499510201536636) (7884271700830662328279449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7884271700830662328279449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7884271700830662328279449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (897914548499510201536636 : Int) * 7884271700830662328279449 = (897914548499510201536636 : Int) * 7884271700830662328279449 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH5)) = q11EdgeS003G025082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 4 1 q11EdgeS003G025082E0LogH5 q11EdgeS003G025082E0LogH4 q11EdgeS003G025082E0LogH5_exact hBridge32
theorem q11EdgeS003G025082E0LogH3_exact : hsum (q11EdgeS003G025082E0LogY ^ 2) 3 3 = q11EdgeS003G025082E0LogH3 := by
  have hBridge1 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt2 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge6 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge8 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogH3 = N3.frac (7074979131313198472765076635241955457050706352589) (48348020196403841647151863501940516187234272245023) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082E0LogH4 = N3.frac (897914548499510201536636) (7884271700830662328279449) := rfl
  have hInt19 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7884271700830662328279449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6906860028057691663878837643134359455319181749289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26747550522397831371025 : Int) * (897914548499510201536636 : Int) * (6906860028057691663878837643134359455319181749289 : Int) = (24017014750786686983748427443942285961646371900 : Int) * 876030188981184703142161 * 7884271700830662328279449 := rfl
  have hBridge23 : ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH4) = N3.frac (24017014750786686983748427443942285961646371900) (6906860028057691663878837643134359455319181749289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6906860028057691663878837643134359455319181749289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48348020196403841647151863501940516187234272245023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6906860028057691663878837643134359455319181749289 + (24017014750786686983748427443942285961646371900 : Int) * 7) * (48348020196403841647151863501940516187234272245023 : Int) = (7074979131313198472765076635241955457050706352589 : Int) * 7 * 6906860028057691663878837643134359455319181749289 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH4)) = N3.frac (7074979131313198472765076635241955457050706352589) (48348020196403841647151863501940516187234272245023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48348020196403841647151863501940516187234272245023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48348020196403841647151863501940516187234272245023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7074979131313198472765076635241955457050706352589 : Int) * 48348020196403841647151863501940516187234272245023 = (7074979131313198472765076635241955457050706352589 : Int) * 48348020196403841647151863501940516187234272245023 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH4)) = q11EdgeS003G025082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 3 2 q11EdgeS003G025082E0LogH4 q11EdgeS003G025082E0LogH3 q11EdgeS003G025082E0LogH4_exact hBridge32
theorem q11EdgeS003G025082E0LogH2_exact : hsum (q11EdgeS003G025082E0LogY ^ 2) 2 4 = q11EdgeS003G025082E0LogH2 := by
  have hBridge1 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt2 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge6 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge8 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogH2 = N3.frac (43300517078320342651013788189893157457979058432256903710234712654435383328) (211771626347608960829981922909579936393843420404940991400857234298968573515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082E0LogH3 = N3.frac (7074979131313198472765076635241955457050706352589) (48348020196403841647151863501940516187234272245023) := rfl
  have hInt19 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48348020196403841647151863501940516187234272245023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42354325269521792165996384581915987278768684080988198280171446859793714703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26747550522397831371025 : Int) * (7074979131313198472765076635241955457050706352589 : Int) * (42354325269521792165996384581915987278768684080988198280171446859793714703 : Int) = (189238361759710097003480721595434035842074870253741086012653158928333725 : Int) * 876030188981184703142161 * 48348020196403841647151863501940516187234272245023 := rfl
  have hBridge23 : ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH3) = N3.frac (189238361759710097003480721595434035842074870253741086012653158928333725) (42354325269521792165996384581915987278768684080988198280171446859793714703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42354325269521792165996384581915987278768684080988198280171446859793714703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (211771626347608960829981922909579936393843420404940991400857234298968573515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42354325269521792165996384581915987278768684080988198280171446859793714703 + (189238361759710097003480721595434035842074870253741086012653158928333725 : Int) * 5) * (211771626347608960829981922909579936393843420404940991400857234298968573515 : Int) = (43300517078320342651013788189893157457979058432256903710234712654435383328 : Int) * 5 * 42354325269521792165996384581915987278768684080988198280171446859793714703 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH3)) = N3.frac (43300517078320342651013788189893157457979058432256903710234712654435383328) (211771626347608960829981922909579936393843420404940991400857234298968573515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (211771626347608960829981922909579936393843420404940991400857234298968573515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (211771626347608960829981922909579936393843420404940991400857234298968573515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43300517078320342651013788189893157457979058432256903710234712654435383328 : Int) * 211771626347608960829981922909579936393843420404940991400857234298968573515 = (43300517078320342651013788189893157457979058432256903710234712654435383328 : Int) * 211771626347608960829981922909579936393843420404940991400857234298968573515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH3)) = q11EdgeS003G025082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 2 3 q11EdgeS003G025082E0LogH3 q11EdgeS003G025082E0LogH2 q11EdgeS003G025082E0LogH3_exact hBridge32
theorem q11EdgeS003G025082E0LogH1_exact : hsum (q11EdgeS003G025082E0LogY ^ 2) 1 5 = q11EdgeS003G025082E0LogH1 := by
  have hBridge1 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt2 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge6 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge8 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogH1 = N3.frac (12599525743649578809219076406562268463875754654929873374623639594754676333735957429617504095085301) (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082E0LogH2 = N3.frac (43300517078320342651013788189893157457979058432256903710234712654435383328) (211771626347608960829981922909579936393843420404940991400857234298968573515) := rfl
  have hInt19 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (211771626347608960829981922909579936393843420404940991400857234298968573515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26747550522397831371025 : Int) * (43300517078320342651013788189893157457979058432256903710234712654435383328 : Int) * (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 : Int) = (231636553639664700006740464669754951470232021062911131822927115258145445601995488562529933454240 : Int) * 876030188981184703142161 * 211771626347608960829981922909579936393843420404940991400857234298968573515 := rfl
  have hBridge23 : ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH2) = N3.frac (231636553639664700006740464669754951470232021062911131822927115258145445601995488562529933454240) (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 + (231636553639664700006740464669754951470232021062911131822927115258145445601995488562529933454240 : Int) * 3) * (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 : Int) = (12599525743649578809219076406562268463875754654929873374623639594754676333735957429617504095085301 : Int) * 3 * 37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH2)) = N3.frac (12599525743649578809219076406562268463875754654929873374623639594754676333735957429617504095085301) (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12599525743649578809219076406562268463875754654929873374623639594754676333735957429617504095085301 : Int) * 37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 = (12599525743649578809219076406562268463875754654929873374623639594754676333735957429617504095085301 : Int) * 37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH2)) = q11EdgeS003G025082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 1 4 q11EdgeS003G025082E0LogH2 q11EdgeS003G025082E0LogH1 q11EdgeS003G025082E0LogH2_exact hBridge32
theorem q11EdgeS003G025082E0LogH0_exact : hsum (q11EdgeS003G025082E0LogY ^ 2) 0 6 = q11EdgeS003G025082E0LogH0 := by
  have hBridge1 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt2 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge6 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge8 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082E0LogH0 = N3.frac (32840939364654728603520933213793349378633600007973265041786108888541329320601089935268079542575825489265855753215703591988) (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082E0LogH1 = N3.frac (12599525743649578809219076406562268463875754654929873374623639594754676333735957429617504095085301) (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183) := rfl
  have hInt19 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26747550522397831371025 : Int) * (12599525743649578809219076406562268463875754654929873374623639594754676333735957429617504095085301 : Int) * (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 : Int) = (337006451386519216464468740175537900152850977133631276614435710096076477415716982641115746323401746992563459261154803525 : Int) * 876030188981184703142161 * 37103667570029742327637007825677540537216567901600886728402137438489592664401885823164922484893183 := rfl
  have hBridge23 : ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH1) = N3.frac (337006451386519216464468740175537900152850977133631276614435710096076477415716982641115746323401746992563459261154803525) (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 + (337006451386519216464468740175537900152850977133631276614435710096076477415716982641115746323401746992563459261154803525 : Int) * 1) * (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 : Int) = (32840939364654728603520933213793349378633600007973265041786108888541329320601089935268079542575825489265855753215703591988 : Int) * 1 * 32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH1)) = N3.frac (32840939364654728603520933213793349378633600007973265041786108888541329320601089935268079542575825489265855753215703591988) (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32840939364654728603520933213793349378633600007973265041786108888541329320601089935268079542575825489265855753215703591988 : Int) * 32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 = (32840939364654728603520933213793349378633600007973265041786108888541329320601089935268079542575825489265855753215703591988 : Int) * 32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082E0LogY ^ 2) * q11EdgeS003G025082E0LogH1)) = q11EdgeS003G025082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 0 5 q11EdgeS003G025082E0LogH1 q11EdgeS003G025082E0LogH0 q11EdgeS003G025082E0LogH1_exact hBridge32
theorem q11EdgeS003G025082E0LogP0_exact : (q11EdgeS003G025082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082E0LogP0 := by
  have hBridge1 : q11EdgeS003G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082E0LogP1_exact : (q11EdgeS003G025082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082E0LogP1 := by
  have hBridge1 : q11EdgeS003G025082E0LogP1 = N3.frac (26747550522397831371025) (876030188981184703142161) := rfl
  have hBridge2 : q11EdgeS003G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt4 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge8 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge10 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26747550522397831371025 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 1 * 876030188981184703142161 := rfl
  have hBridge15 : (q11EdgeS003G025082E0LogP0 * (q11EdgeS003G025082E0LogY ^ 2)) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26747550522397831371025 : Int) * 876030188981184703142161 = (26747550522397831371025 : Int) * 876030188981184703142161 := rfl
  have hBridge19 : (q11EdgeS003G025082E0LogP0 * (q11EdgeS003G025082E0LogY ^ 2)) = q11EdgeS003G025082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 0 q11EdgeS003G025082E0LogP0 q11EdgeS003G025082E0LogP1 q11EdgeS003G025082E0LogP0_exact hBridge19
theorem q11EdgeS003G025082E0LogP2_exact : (q11EdgeS003G025082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082E0LogP2 := by
  have hBridge1 : q11EdgeS003G025082E0LogP2 = N3.frac (715431458948224501875613698649871631209550625) (767428892006410184875426404792706606146575749921) := rfl
  have hBridge2 : q11EdgeS003G025082E0LogP1 = N3.frac (26747550522397831371025) (876030188981184703142161) := rfl
  have hBridge3 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt4 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge8 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge10 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge9.trans hBridge8
  have hInt11 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (767428892006410184875426404792706606146575749921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26747550522397831371025 : Int) * (26747550522397831371025 : Int) * (767428892006410184875426404792706606146575749921 : Int) = (715431458948224501875613698649871631209550625 : Int) * 876030188981184703142161 * 876030188981184703142161 := rfl
  have hBridge15 : (q11EdgeS003G025082E0LogP1 * (q11EdgeS003G025082E0LogY ^ 2)) = N3.frac (715431458948224501875613698649871631209550625) (767428892006410184875426404792706606146575749921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (767428892006410184875426404792706606146575749921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (767428892006410184875426404792706606146575749921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (715431458948224501875613698649871631209550625 : Int) * 767428892006410184875426404792706606146575749921 = (715431458948224501875613698649871631209550625 : Int) * 767428892006410184875426404792706606146575749921 := rfl
  have hBridge19 : (q11EdgeS003G025082E0LogP1 * (q11EdgeS003G025082E0LogY ^ 2)) = q11EdgeS003G025082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 1 q11EdgeS003G025082E0LogP1 q11EdgeS003G025082E0LogP2 q11EdgeS003G025082E0LogP1_exact hBridge19
theorem q11EdgeS003G025082E0LogP3_exact : (q11EdgeS003G025082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082E0LogP3 := by
  have hBridge1 : q11EdgeS003G025082E0LogP3 = N3.frac (19136039093530424924304049322463397726339156933588524954217895640625) (672290877293996701047561660030412496488391810809336480637642013647519281) := rfl
  have hBridge2 : q11EdgeS003G025082E0LogP2 = N3.frac (715431458948224501875613698649871631209550625) (767428892006410184875426404792706606146575749921) := rfl
  have hBridge3 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt4 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge8 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge10 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge9.trans hBridge8
  have hInt11 : (767428892006410184875426404792706606146575749921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672290877293996701047561660030412496488391810809336480637642013647519281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (715431458948224501875613698649871631209550625 : Int) * (26747550522397831371025 : Int) * (672290877293996701047561660030412496488391810809336480637642013647519281 : Int) = (19136039093530424924304049322463397726339156933588524954217895640625 : Int) * 767428892006410184875426404792706606146575749921 * 876030188981184703142161 := rfl
  have hBridge15 : (q11EdgeS003G025082E0LogP2 * (q11EdgeS003G025082E0LogY ^ 2)) = N3.frac (19136039093530424924304049322463397726339156933588524954217895640625) (672290877293996701047561660030412496488391810809336480637642013647519281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672290877293996701047561660030412496488391810809336480637642013647519281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672290877293996701047561660030412496488391810809336480637642013647519281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19136039093530424924304049322463397726339156933588524954217895640625 : Int) * 672290877293996701047561660030412496488391810809336480637642013647519281 = (19136039093530424924304049322463397726339156933588524954217895640625 : Int) * 672290877293996701047561660030412496488391810809336480637642013647519281 := rfl
  have hBridge19 : (q11EdgeS003G025082E0LogP2 * (q11EdgeS003G025082E0LogY ^ 2)) = q11EdgeS003G025082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 2 q11EdgeS003G025082E0LogP2 q11EdgeS003G025082E0LogP3 q11EdgeS003G025082E0LogP2_exact hBridge19
theorem q11EdgeS003G025082E0LogP4_exact : (q11EdgeS003G025082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082E0LogP4 := by
  have hBridge1 : q11EdgeS003G025082E0LogP4 = N3.frac (511842172452785040675517792096956311966951366035895044529433058399884673935550214437890625) (588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241) := rfl
  have hBridge2 : q11EdgeS003G025082E0LogP3 = N3.frac (19136039093530424924304049322463397726339156933588524954217895640625) (672290877293996701047561660030412496488391810809336480637642013647519281) := rfl
  have hBridge3 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt4 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge8 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge10 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge9.trans hBridge8
  have hInt11 : (672290877293996701047561660030412496488391810809336480637642013647519281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19136039093530424924304049322463397726339156933588524954217895640625 : Int) * (26747550522397831371025 : Int) * (588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241 : Int) = (511842172452785040675517792096956311966951366035895044529433058399884673935550214437890625 : Int) * 672290877293996701047561660030412496488391810809336480637642013647519281 * 876030188981184703142161 := rfl
  have hBridge15 : (q11EdgeS003G025082E0LogP3 * (q11EdgeS003G025082E0LogY ^ 2)) = N3.frac (511842172452785040675517792096956311966951366035895044529433058399884673935550214437890625) (588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (511842172452785040675517792096956311966951366035895044529433058399884673935550214437890625 : Int) * 588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241 = (511842172452785040675517792096956311966951366035895044529433058399884673935550214437890625 : Int) * 588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241 := rfl
  have hBridge19 : (q11EdgeS003G025082E0LogP3 * (q11EdgeS003G025082E0LogY ^ 2)) = q11EdgeS003G025082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 3 q11EdgeS003G025082E0LogP3 q11EdgeS003G025082E0LogP4 q11EdgeS003G025082E0LogP3_exact hBridge19
theorem q11EdgeS003G025082E0LogP5_exact : (q11EdgeS003G025082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082E0LogP5 := by
  have hBridge1 : q11EdgeS003G025082E0LogP5 = N3.frac (13690524367174731408289543112434782912144537896681357445480007190496039574653810945079078347595215027052744140625) (515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801) := rfl
  have hBridge2 : q11EdgeS003G025082E0LogP4 = N3.frac (511842172452785040675517792096956311966951366035895044529433058399884673935550214437890625) (588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241) := rfl
  have hBridge3 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt4 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge8 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge10 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge9.trans hBridge8
  have hInt11 : (588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (511842172452785040675517792096956311966951366035895044529433058399884673935550214437890625 : Int) * (26747550522397831371025 : Int) * (515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801 : Int) = (13690524367174731408289543112434782912144537896681357445480007190496039574653810945079078347595215027052744140625 : Int) * 588947104286186386152968378185357786305024887326998202038129165690310994673045806716903531506241 * 876030188981184703142161 := rfl
  have hBridge15 : (q11EdgeS003G025082E0LogP4 * (q11EdgeS003G025082E0LogY ^ 2)) = N3.frac (13690524367174731408289543112434782912144537896681357445480007190496039574653810945079078347595215027052744140625) (515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13690524367174731408289543112434782912144537896681357445480007190496039574653810945079078347595215027052744140625 : Int) * 515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801 = (13690524367174731408289543112434782912144537896681357445480007190496039574653810945079078347595215027052744140625 : Int) * 515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801 := rfl
  have hBridge19 : (q11EdgeS003G025082E0LogP4 * (q11EdgeS003G025082E0LogY ^ 2)) = q11EdgeS003G025082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 4 q11EdgeS003G025082E0LogP4 q11EdgeS003G025082E0LogP5 q11EdgeS003G025082E0LogP4_exact hBridge19
theorem q11EdgeS003G025082E0LogP6_exact : (q11EdgeS003G025082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082E0LogP6 := by
  have hBridge1 : q11EdgeS003G025082E0LogP6 = N3.frac (366187992189124726824049057906042440359279090169664928042919167098809499713786096687156398835521251857614066566048735822703379150390625) (451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961) := rfl
  have hBridge2 : q11EdgeS003G025082E0LogP5 = N3.frac (13690524367174731408289543112434782912144537896681357445480007190496039574653810945079078347595215027052744140625) (515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801) := rfl
  have hBridge3 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hInt4 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge8 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge10 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge9.trans hBridge8
  have hInt11 : (515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13690524367174731408289543112434782912144537896681357445480007190496039574653810945079078347595215027052744140625 : Int) * (26747550522397831371025 : Int) * (451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961 : Int) = (366187992189124726824049057906042440359279090169664928042919167098809499713786096687156398835521251857614066566048735822703379150390625 : Int) * 515935443067749355350102610692346213944138873505391012145582113943575441955323380200427996765911487972591941173881726801 * 876030188981184703142161 := rfl
  have hBridge15 : (q11EdgeS003G025082E0LogP5 * (q11EdgeS003G025082E0LogY ^ 2)) = N3.frac (366187992189124726824049057906042440359279090169664928042919167098809499713786096687156398835521251857614066566048735822703379150390625) (451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (366187992189124726824049057906042440359279090169664928042919167098809499713786096687156398835521251857614066566048735822703379150390625 : Int) * 451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961 = (366187992189124726824049057906042440359279090169664928042919167098809499713786096687156398835521251857614066566048735822703379150390625 : Int) * 451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961 := rfl
  have hBridge19 : (q11EdgeS003G025082E0LogP5 * (q11EdgeS003G025082E0LogY ^ 2)) = q11EdgeS003G025082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0LogY ^ 2) 5 q11EdgeS003G025082E0LogP5 q11EdgeS003G025082E0LogP6 q11EdgeS003G025082E0LogP5_exact hBridge19
def q11EdgeS003G025082E0LogPositive : QI := ⟨((1898137597199 : Rat) / 1099511627776), ((474534399461 : Rat) / 274877906944)⟩
theorem q11EdgeS003G025082E0LogPositive_exact : logPos q11EdgeS003G025082E0LogArgument q11EdgeS003G025082E0LogK = q11EdgeS003G025082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082E0LogArgument q11EdgeS003G025082E0LogK q11EdgeS003G025082E0LogDown q11EdgeS003G025082E0LogUp q11EdgeS003G025082E0LogY q11EdgeS003G025082E0LogH0 q11EdgeS003G025082E0LogP6 q11EdgeS003G025082E0LogPositive
    q11EdgeS003G025082E0LogDown_exact q11EdgeS003G025082E0LogUp_exact q11EdgeS003G025082E0LogY_exact q11EdgeS003G025082E0LogH0_exact q11EdgeS003G025082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082E0LogDown = N3.frac (386209029993) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G025082E0LogUp = N3.frac (772418059987) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G025082E0LogY = N3.frac (-163546783895) (935964843881) := rfl
  have hBridge7 : q11EdgeS003G025082E0LogH0 = N3.frac (32840939364654728603520933213793349378633600007973265041786108888541329320601089935268079542575825489265855753215703591988) (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463) := rfl
  have hBridge8 : q11EdgeS003G025082E0LogP6 = N3.frac (366187992189124726824049057906042440359279090169664928042919167098809499713786096687156398835521251857614066566048735822703379150390625) (451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (386209029993 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386209029992 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (935964843881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935964843880 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-163546783895 : Int) * 1 < (0 : Int) * 935964843881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163546783894 rfl
  have hBridge16 : q11EdgeS003G025082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G025082E0LogY) = N3.frac (163546783895) (935964843881) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-163546783895) (935964843881))
  have hInt18 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-163546783895 : Int) * (32840939364654728603520933213793349378633600007973265041786108888541329320601089935268079542575825489265855753215703591988 : Int) * (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 : Int) = (-5371030013179985500209913200424988744015621910889873854726550895207207428172373627144748143841318982944195553073411126679236689433260 : Int) * 935964843881 * 32503932913268209387056464473617811478480749030839633765171673178445252843185372952626963796252423742273292293954548788463 := rfl
  have hBridge22 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0) = N3.frac (-5371030013179985500209913200424988744015621910889873854726550895207207428172373627144748143841318982944195553073411126679236689433260) (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5371030013179985500209913200424988744015621910889873854726550895207207428172373627144748143841318982944195553073411126679236689433260 : Int) * (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 : Int) = (-10742060026359971000419826400849977488031243821779747709453101790414414856344747254289496287682637965888391106146822253358473378866520 : Int) * 1 * 30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) = N3.frac (-10742060026359971000419826400849977488031243821779747709453101790414414856344747254289496287682637965888391106146822253358473378866520) (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (423032732488678928895801153629807133947580978455401209550627610670849130157049824920780460884224160912848404381867174224745249883870705174137440881535005641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163546783895 : Int) * (366187992189124726824049057906042440359279090169664928042919167098809499713786096687156398835521251857614066566048735822703379150390625 : Int) * (423032732488678928895801153629807133947580978455401209550627610670849130157049824920780460884224160912848404381867174224745249883870705174137440881535005641 : Int) = (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375 : Int) * 935964843881 * 451975023692731729051178154493693071160192480395624896695058958194760086717772356031136754162028584332308325372754988801804925005586525266756961 := rfl
  have hBridge32 : ((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) = N3.frac (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375) (423032732488678928895801153629807133947580978455401209550627610670849130157049824920780460884224160912848404381867174224745249883870705174137440881535005641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (935964843881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-163546783895 : Int) * (-163546783895 : Int) * (876030188981184703142161 : Int) = (26747550522397831371025 : Int) * 935964843881 * 935964843881 := rfl
  have hBridge37 : (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) = N3.frac (26747550522397831371025) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G025082E0LogY ^ 2) = (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogY) := pow_two q11EdgeS003G025082E0LogY
  have hBridge39 : (q11EdgeS003G025082E0LogY ^ 2) = N3.frac (26747550522397831371025) (876030188981184703142161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 876030188981184703142161 - (26747550522397831371025 : Int) * 1) * (876030188981184703142161 : Int) = (849282638458786871771136 : Int) * 1 * 876030188981184703142161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2)) = N3.frac (849282638458786871771136) (876030188981184703142161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (423032732488678928895801153629807133947580978455401209550627610670849130157049824920780460884224160912848404381867174224745249883870705174137440881535005641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (876030188981184703142161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (410116408910802812347880047094911110164378955181498504607165835639244629143766592636162315923703374358352478916878068575256143688295499435535969844373487616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (849282638458786871771136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375 : Int) * 876030188981184703142161 * (410116408910802812347880047094911110164378955181498504607165835639244629143766592636162315923703374358352478916878068575256143688295499435535969844373487616 : Int) = (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375 : Int) * 423032732488678928895801153629807133947580978455401209550627610670849130157049824920780460884224160912848404381867174224745249883870705174137440881535005641 * (849282638458786871771136 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))) = N3.frac (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375) (410116408910802812347880047094911110164378955181498504607165835639244629143766592636162315923703374358352478916878068575256143688295499435535969844373487616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (410116408910802812347880047094911110164378955181498504607165835639244629143766592636162315923703374358352478916878068575256143688295499435535969844373487616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375 : Int) * (205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808 : Int) = (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375 : Int) * 1 * 410116408910802812347880047094911110164378955181498504607165835639244629143766592636162315923703374358352478916878068575256143688295499435535969844373487616 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2)))) = N3.frac (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375) (205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G025082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G025082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G025082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G025082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((772418059987 : Int) * 549755813888 - (386209029993 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G025082E0LogUp - q11EdgeS003G025082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (772418059986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (386209029993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (772418059986 : Int) = (1 : Int) * 1099511627776 * (386209029993 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G025082E0LogUp - q11EdgeS003G025082E0LogDown) / q11EdgeS003G025082E0LogDown) = N3.frac (1) (772418059986) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10742060026359971000419826400849977488031243821779747709453101790414414856344747254289496287682637965888391106146822253358473378866520 : Int) * 205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808 - (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375 : Int) * 30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903) * (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) = (-1520507514869276541012057837781698340451109205534627736060988780359621649730445597433665009189798807154885422855026846142455471357251026855260196776644132995 : Int) * 30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 * 205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) = N3.frac (-1520507514869276541012057837781698340451109205534627736060988780359621649730445597433665009189798807154885422855026846142455471357251026855260196776644132995) (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G025082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1520507514869276541012057837781698340451109205534627736060988780359621649730445597433665009189798807154885422855026846142455471357251026855260196776644132995 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968) * (2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 : Int) = (3544821744000597177302258676436347680655702968651923338695423189531767943343078130857548226528709698969779410572531169771329510317384258955447487483192460328288472795035809 : Int) * 4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) + ((q11EdgeS003G025082E0LogK : Rat) * L2.lo)) = N3.frac (3544821744000597177302258676436347680655702968651923338695423189531767943343078130857548226528709698969779410572531169771329510317384258955447487483192460328288472795035809) (2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10742060026359971000419826400849977488031243821779747709453101790414414856344747254289496287682637965888391106146822253358473378866520 : Int) * 205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808 + (59888868423498729667093660962237864208137443517970408871196026306462391361463639107149942982419423827237075054989717341633614584595184251708984375 : Int) * 30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903) * (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) = (-1520507512353944067225111191763764580037118908792855108306231607769388544859025160252192166689501201893269622111069693832887343008639214302262458204866789245 : Int) * 30422538494685577112436722473181517763717124057713759871366121301627066131677568970348256178390438880804679801947049616903569488944903 * 205058204455401406173940023547455555082189477590749252303582917819622314571883296318081157961851687179176239458439034287628071844147749717767984922186743808 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) = N3.frac (-1520507512353944067225111191763764580037118908792855108306231607769388544859025160252192166689501201893269622111069693832887343008639214302262458204866789245) (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (772418059986 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1520507512353944067225111191763764580037118908792855108306231607769388544859025160252192166689501201893269622111069693832887343008639214302262458204866789245 : Int) * 772418059986 + (1 : Int) * 4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968) * (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) = (-1520507512348369078088216231827730368287071213609204629235381243388515386124823253025568832786805515321885435362818261644594464705565500819993368415815384957 : Int) * 4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 * 772418059986 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) + ((q11EdgeS003G025082E0LogUp - q11EdgeS003G025082E0LogDown) / q11EdgeS003G025082E0LogDown)) = N3.frac (-1520507512348369078088216231827730368287071213609204629235381243388515386124823253025568832786805515321885435362818261644594464705565500819993368415815384957) (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G025082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1520507512348369078088216231827730368287071213609204629235381243388515386124823253025568832786805515321885435362818261644594464705565500819993368415815384957 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968) * (2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 : Int) = (3544821745202659528022073107071160160033924582254043169206414035240292392930303123719645195284919043595747914736180366772857825736374959293519023016625447670273881125046111 : Int) * 4306222293563429529652740494496566656725979029405734298375241274212068606009549222679704317198885430762701028627219720040189508727102744073127683365921619968 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) + ((q11EdgeS003G025082E0LogUp - q11EdgeS003G025082E0LogDown) / q11EdgeS003G025082E0LogDown)) + ((q11EdgeS003G025082E0LogK : Rat) * L2.hi)) = N3.frac (3544821745202659528022073107071160160033924582254043169206414035240292392930303123719645195284919043595747914736180366772857825736374959293519023016625447670273881125046111) (2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1898137597199 : Int) * 2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 ≤ (3544821744000597177302258676436347680655702968651923338695423189531767943343078130857548226528709698969779410572531169771329510317384258955447487483192460328288472795035809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533856299186223535017762696408820884166735484094500837508018242419311882108241089638187870345194218024074163614400150528507418272413649366169343959146062966914765799030784 rfl
  have hInt115 : (3544821744000597177302258676436347680655702968651923338695423189531767943343078130857548226528709698969779410572531169771329510317384258955447487483192460328288472795035809 : Int) * 1099511627776 < ((1898137597199 : Int)+1) * 2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519510501867505298015198431109149514128657043202392424580395603697740485106700518161201166405067770979441570403553588656916198483597714651854949638037937033085234200969215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) + ((q11EdgeS003G025082E0LogK : Rat) * L2.lo))) = N3.frac (1898137597199) 1099511627776 := root129_rdn_cert (1898137597199 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1898137597844 : Int)-1) * 2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 < (3544821745202659528022073107071160160033924582254043169206414035240292392930303123719645195284919043595747914736180366772857825736374959293519023016625447670273881125046111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 847168348773024985728106788502763117666025554244014676184082947781790592240064876726798820297261193241703539437888561205322619120362760855252649173429963536571708668379135 rfl
  have hInt119 : (3544821745202659528022073107071160160033924582254043169206414035240292392930303123719645195284919043595747914736180366772857825736374959293519023016625447670273881125046111 : Int) * 1099511627776 ≤ (1898137597844 : Int) * 2053366801053728833032961127517970398295392527296893262088413846117052367214941607799389036750261989003515734017953739185423616756011364018024293597184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206198452280703847304854339015207280629366973052878585904330898335261774974876731072590216453000795761812194580065177980100997635648603162771644423754036463428291331620864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) + ((q11EdgeS003G025082E0LogUp - q11EdgeS003G025082E0LogDown) / q11EdgeS003G025082E0LogDown)) + ((q11EdgeS003G025082E0LogK : Rat) * L2.hi))) = N3.frac (1898137597844) 1099511627776 := root129_rup_cert (1898137597844 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G025082E0LogPositive.lo = N3.frac (1898137597199) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G025082E0LogPositive.hi = N3.frac (474534399461) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1898137597199 : Int) * 1099511627776 = (1898137597199 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) + ((q11EdgeS003G025082E0LogK : Rat) * L2.lo))) = q11EdgeS003G025082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1898137597844 : Int) * 274877906944 = (474534399461 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G025082E0LogY * q11EdgeS003G025082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082E0LogY) * q11EdgeS003G025082E0LogP6) / ((1 : Rat) - (q11EdgeS003G025082E0LogY ^ 2))))) + ((q11EdgeS003G025082E0LogUp - q11EdgeS003G025082E0LogDown) / q11EdgeS003G025082E0LogDown)) + ((q11EdgeS003G025082E0LogK : Rat) * L2.hi))) = q11EdgeS003G025082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G025082E0LogValue : QI := ⟨((1898137597199 : Rat) / 1099511627776), ((474534399461 : Rat) / 274877906944)⟩
theorem q11EdgeS003G025082E0LogValue_exact : logI q11EdgeS003G025082E0LogArgument = q11EdgeS003G025082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082E0LogArgument q11EdgeS003G025082E0LogK q11EdgeS003G025082E0LogPositive q11EdgeS003G025082E0LogValue q11EdgeS003G025082E0LogK_exact q11EdgeS003G025082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082E0LogArgument = N3.frac (147582339525700244452082802143632950774513521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (147582339525700244452082802143632950774513521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147582339525700244452082802143632950774513520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082E0LogPositive.lo = N3.frac (1898137597199) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082E0LogPositive.hi = N3.frac (474534399461) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G025082E0LogValue.lo = N3.frac (1898137597199) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082E0LogValue.hi = N3.frac (474534399461) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1898137597199 : Int) * 1099511627776 = (1898137597199 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082E0LogPositive.lo = q11EdgeS003G025082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (474534399461 : Int) * 274877906944 = (474534399461 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G025082E0LogPositive.hi = q11EdgeS003G025082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082E0AtanMagnitude : Rat := ((12013310010838903095961 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082E0AtanReduced : Rat := ((1806300669650000000000 : Rat) / 12013310010838903095961)
def q11EdgeS003G025082E0AtanRatio : Rat := ((-4788107332238903095961 : Rat) / 49859540713005612383844)
def q11EdgeS003G025082E0AtanDown : Rat := ((-105588210633 : Rat) / 1099511627776)
def q11EdgeS003G025082E0AtanUp : Rat := ((-13198526329 : Rat) / 137438953472)
def q11EdgeS003G025082E0AtanIndex : Nat := 1
theorem q11EdgeS003G025082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082E0AtanArgument = q11EdgeS003G025082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082E0AtanArgument = N3.frac (12013310010838903095961) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (12013310010838903095961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12013310010838903095961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082E0AtanMagnitude = N3.frac (12013310010838903095961) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12013310010838903095961 : Int) * 1806300669650000000000 = (12013310010838903095961 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082E0AtanArgument = q11EdgeS003G025082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082E0AtanMagnitude = q11EdgeS003G025082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G025082E0AtanMagnitude = N3.frac (12013310010838903095961) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (12013310010838903095961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10207009341188903095960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (12013310010838903095961 : Int) = (1806300669650000000000 : Int) * 1 * (12013310010838903095961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082E0AtanMagnitude) = N3.frac (1806300669650000000000) (12013310010838903095961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082E0AtanReduced = N3.frac (1806300669650000000000) (12013310010838903095961) := rfl
  have hInt14 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 12013310010838903095961 = (1806300669650000000000 : Int) * 12013310010838903095961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082E0AtanMagnitude) = q11EdgeS003G025082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082E0AtanIndex_exact : atIdx q11EdgeS003G025082E0AtanReduced = q11EdgeS003G025082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G025082E0AtanReduced = N3.frac (1806300669650000000000) (12013310010838903095961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12013310010838903095961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12013310010838903095960 rfl
  have hInt12 : (1 : Int) * 12013310010838903095961 ≤ (1806300669650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2437095346361096904039 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G025082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12013310010838903095961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12013310010838903095960 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1806300669650000000000 : Int) * 8 < (3 : Int) * 12013310010838903095961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21589524675316709287882 rfl
  have hBridge25 : q11EdgeS003G025082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G025082E0AtanIndex]
theorem q11EdgeS003G025082E0AtanRatio_exact : (q11EdgeS003G025082E0AtanReduced - (q11EdgeS003G025082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082E0AtanReduced * ((q11EdgeS003G025082E0AtanIndex : Rat) / 4)) = q11EdgeS003G025082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G025082E0AtanReduced = N3.frac (1806300669650000000000) (12013310010838903095961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G025082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G025082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G025082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48053240043355612383844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 4 - (1 : Int) * 12013310010838903095961) * (48053240043355612383844 : Int) = (-4788107332238903095961 : Int) * 12013310010838903095961 * 4 := rfl
  have hBridge16 : (q11EdgeS003G025082E0AtanReduced - ((q11EdgeS003G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4788107332238903095961) (48053240043355612383844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (1 : Int) * (12013310010838903095961 : Int) = (451575167412500000000 : Int) * 12013310010838903095961 * 4 := rfl
  have hBridge22 : (q11EdgeS003G025082E0AtanReduced * ((q11EdgeS003G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (451575167412500000000) (12013310010838903095961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12013310010838903095961 + (451575167412500000000 : Int) * 1) * (12013310010838903095961 : Int) = (12464885178251403095961 : Int) * 1 * 12013310010838903095961 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082E0AtanReduced * ((q11EdgeS003G025082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12464885178251403095961) (12013310010838903095961) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48053240043355612383844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12013310010838903095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49859540713005612383844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12464885178251403095961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4788107332238903095961 : Int) * 12013310010838903095961 * (49859540713005612383844 : Int) = (-4788107332238903095961 : Int) * 48053240043355612383844 * (12464885178251403095961 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082E0AtanReduced - ((q11EdgeS003G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082E0AtanReduced * ((q11EdgeS003G025082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4788107332238903095961) (49859540713005612383844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082E0AtanRatio = N3.frac (-4788107332238903095961) (49859540713005612383844) := rfl
  have hInt35 : (49859540713005612383844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49859540713005612383844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4788107332238903095961 : Int) * 49859540713005612383844 = (-4788107332238903095961 : Int) * 49859540713005612383844 := rfl
  have hBridge38 : ((q11EdgeS003G025082E0AtanReduced - ((q11EdgeS003G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082E0AtanReduced * ((q11EdgeS003G025082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082E0AtanDown_exact : rdn q11EdgeS003G025082E0AtanRatio = q11EdgeS003G025082E0AtanDown := by
  have hBridge1 : q11EdgeS003G025082E0AtanRatio = N3.frac (-4788107332238903095961) (49859540713005612383844) := rfl
  have hInt2 : 0 < (49859540713005612383844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-105588210633 : Int) * 49859540713005612383844 ≤ (-4788107332238903095961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33278417343668477200516 rfl
  have hInt4 : (-4788107332238903095961 : Int) * 1099511627776 < ((-105588210633 : Int)+1) * 49859540713005612383844 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16581123369337135183327 rfl
  have hBridge5 : (rdn q11EdgeS003G025082E0AtanRatio) = N3.frac (-105588210633) 1099511627776 := root129_rdn_cert (-105588210633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105588210633 : Int) * 1099511627776 = (-105588210633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082E0AtanRatio) = q11EdgeS003G025082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082E0AtanUp_exact : rup q11EdgeS003G025082E0AtanRatio = q11EdgeS003G025082E0AtanUp := by
  have hBridge1 : q11EdgeS003G025082E0AtanRatio = N3.frac (-4788107332238903095961) (49859540713005612383844) := rfl
  have hInt2 : 0 < (49859540713005612383844 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-105588210632 : Int)-1) * 49859540713005612383844 < (-4788107332238903095961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33278417343668477200515 rfl
  have hInt4 : (-4788107332238903095961 : Int) * 1099511627776 ≤ (-105588210632 : Int) * 49859540713005612383844 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16581123369337135183328 rfl
  have hBridge5 : (rup q11EdgeS003G025082E0AtanRatio) = N3.frac (-105588210632) 1099511627776 := root129_rup_cert (-105588210632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082E0AtanUp = N3.frac (-13198526329) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105588210632 : Int) * 137438953472 = (-13198526329 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082E0AtanRatio) = q11EdgeS003G025082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082E0AtanH0 : Rat := ((991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G025082E0AtanH1 : Rat := ((817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G025082E0AtanH2 : Rat := ((135157428476141248729422619758136649635475320557671162728665964340542639757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G025082E0AtanH3 : Rat := ((15962074970156571091622309436644852803043131225191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G025082E0AtanH4 : Rat := ((13197844183738811953421735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G025082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082E0AtanP1 : Rat := ((11148870224678774260689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G025082E0AtanP2 : Rat := ((124297307286728942464087146145645898530754721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G025082E0AtanP3 : Rat := ((1385774548216760349856053263466527495935535347895925651075971462769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G025082E0AtanP4 : Rat := ((15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G025082E0AtanP5 : Rat := ((172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G025082E0AtanP6 : Rat := ((1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G025082E0AtanH6_exact : hsum (-q11EdgeS003G025082E0AtanDown ^ 2) 6 0 = q11EdgeS003G025082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge8 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (-11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082E0AtanH5_exact : hsum (-q11EdgeS003G025082E0AtanDown ^ 2) 5 1 = q11EdgeS003G025082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge8 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (-11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11148870224678774260689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH6)) = q11EdgeS003G025082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082E0AtanDown ^ 2) 5 0 q11EdgeS003G025082E0AtanH6 q11EdgeS003G025082E0AtanH5 q11EdgeS003G025082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a743b2cabf5694b : q11EdgeS003G025082E0AtanH4 = N3.frac (13197844183738811953421735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanH4_exact : hsum (-q11EdgeS003G025082E0AtanDown ^ 2) 4 2 = q11EdgeS003G025082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge8 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (-11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082E0AtanH4 = N3.frac (13197844183738811953421735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a743b2cabf5694b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11148870224678774260689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11148870224678774260689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH5) = N3.frac (-11148870224678774260689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11148870224678774260689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13197844183738811953421735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH5)) = N3.frac (13197844183738811953421735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13197844183738811953421735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13197844183738811953421735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH5)) = q11EdgeS003G025082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082E0AtanDown ^ 2) 4 1 q11EdgeS003G025082E0AtanH5 q11EdgeS003G025082E0AtanH4 q11EdgeS003G025082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e2ce990576d67dc1 : q11EdgeS003G025082E0AtanH3 = N3.frac (15962074970156571091622309436644852803043131225191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanH3_exact : hsum (-q11EdgeS003G025082E0AtanDown ^ 2) 3 3 = q11EdgeS003G025082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge8 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (-11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082E0AtanH3 = N3.frac (15962074970156571091622309436644852803043131225191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2ce990576d67dc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082E0AtanH4 = N3.frac (13197844183738811953421735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a743b2cabf5694b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11148870224678774260689 : Int) * (13197844183738811953421735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16349005783337286945460531890608630453160963935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH4) = N3.frac (-16349005783337286945460531890608630453160963935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16349005783337286945460531890608630453160963935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15962074970156571091622309436644852803043131225191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH4)) = N3.frac (15962074970156571091622309436644852803043131225191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15962074970156571091622309436644852803043131225191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15962074970156571091622309436644852803043131225191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH4)) = q11EdgeS003G025082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082E0AtanDown ^ 2) 3 2 q11EdgeS003G025082E0AtanH4 q11EdgeS003G025082E0AtanH3 q11EdgeS003G025082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_69f36845f053feeb : q11EdgeS003G025082E0AtanH2 = N3.frac (135157428476141248729422619758136649635475320557671162728665964340542639757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanH2_exact : hsum (-q11EdgeS003G025082E0AtanDown ^ 2) 2 4 = q11EdgeS003G025082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge8 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (-11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082E0AtanH2 = N3.frac (135157428476141248729422619758136649635475320557671162728665964340542639757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69f36845f053feeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082E0AtanH3 = N3.frac (15962074970156571091622309436644852803043131225191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e2ce990576d67dc1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11148870224678774260689 : Int) * (15962074970156571091622309436644852803043131225191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-177959102358868929698257559813615216648187900350299409339542631797816599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH3) = N3.frac (-177959102358868929698257559813615216648187900350299409339542631797816599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-177959102358868929698257559813615216648187900350299409339542631797816599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135157428476141248729422619758136649635475320557671162728665964340542639757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH3)) = N3.frac (135157428476141248729422619758136649635475320557671162728665964340542639757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135157428476141248729422619758136649635475320557671162728665964340542639757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135157428476141248729422619758136649635475320557671162728665964340542639757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH3)) = q11EdgeS003G025082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082E0AtanDown ^ 2) 2 3 q11EdgeS003G025082E0AtanH3 q11EdgeS003G025082E0AtanH2 q11EdgeS003G025082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fad6140ef48b34f1 : q11EdgeS003G025082E0AtanH1 = N3.frac (817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanH1_exact : hsum (-q11EdgeS003G025082E0AtanDown ^ 2) 1 5 = q11EdgeS003G025082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge8 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (-11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082E0AtanH1 = N3.frac (817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fad6140ef48b34f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082E0AtanH2 = N3.frac (135157428476141248729422619758136649635475320557671162728665964340542639757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_69f36845f053feeb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11148870224678774260689 : Int) * (135157428476141248729422619758136649635475320557671162728665964340542639757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1506852629981802245968156850115414874172234023800830282987721087747246884241664963298138133612573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH2) = N3.frac (-1506852629981802245968156850115414874172234023800830282987721087747246884241664963298138133612573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1506852629981802245968156850115414874172234023800830282987721087747246884241664963298138133612573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH2)) = N3.frac (817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH2)) = q11EdgeS003G025082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082E0AtanDown ^ 2) 1 4 q11EdgeS003G025082E0AtanH2 q11EdgeS003G025082E0AtanH1 q11EdgeS003G025082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_18300f35a9f716fe : q11EdgeS003G025082E0AtanH0 = N3.frac (991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanH0_exact : hsum (-q11EdgeS003G025082E0AtanDown ^ 2) 0 6 = q11EdgeS003G025082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge8 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (-11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082E0AtanH0 = N3.frac (991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_18300f35a9f716fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082E0AtanH1 = N3.frac (817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fad6140ef48b34f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11148870224678774260689 : Int) * (817834450939604974984178886324931319499524539035908825580647855748312853772821616868945989069744041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3039310052932358567575300488374033313283402781345586863588668974496175637698497053650816935051865074246607523429412768083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH1) = N3.frac (-3039310052932358567575300488374033313283402781345586863588668974496175637698497053650816935051865074246607523429412768083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3039310052932358567575300488374033313283402781345586863588668974496175637698497053650816935051865074246607523429412768083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH1)) = N3.frac (991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082E0AtanDown ^ 2)) * q11EdgeS003G025082E0AtanH1)) = q11EdgeS003G025082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082E0AtanDown ^ 2) 0 5 q11EdgeS003G025082E0AtanH1 q11EdgeS003G025082E0AtanH0 q11EdgeS003G025082E0AtanH1_exact hBridge33
theorem q11EdgeS003G025082E0AtanP0_exact : (q11EdgeS003G025082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c62c67949ce7559 : q11EdgeS003G025082E0AtanP1 = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanP1_exact : (q11EdgeS003G025082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G025082E0AtanP1 = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c62c67949ce7559
  have hBridge2 : q11EdgeS003G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge10 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11148870224678774260689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082E0AtanP0 * (q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11148870224678774260689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11148870224678774260689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082E0AtanP0 * (q11EdgeS003G025082E0AtanDown ^ 2)) = q11EdgeS003G025082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0AtanDown ^ 2) 0 q11EdgeS003G025082E0AtanP0 q11EdgeS003G025082E0AtanP1 q11EdgeS003G025082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_71cfb91219427775 : q11EdgeS003G025082E0AtanP2 = N3.frac (124297307286728942464087146145645898530754721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanP2_exact : (q11EdgeS003G025082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G025082E0AtanP2 = N3.frac (124297307286728942464087146145645898530754721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71cfb91219427775
  have hBridge2 : q11EdgeS003G025082E0AtanP1 = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9c62c67949ce7559
  have hBridge3 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge10 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11148870224678774260689 : Int) * (11148870224678774260689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (124297307286728942464087146145645898530754721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082E0AtanP1 * (q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (124297307286728942464087146145645898530754721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124297307286728942464087146145645898530754721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (124297307286728942464087146145645898530754721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082E0AtanP1 * (q11EdgeS003G025082E0AtanDown ^ 2)) = q11EdgeS003G025082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0AtanDown ^ 2) 1 q11EdgeS003G025082E0AtanP1 q11EdgeS003G025082E0AtanP2 q11EdgeS003G025082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e0cc11b1c72997c5 : q11EdgeS003G025082E0AtanP3 = N3.frac (1385774548216760349856053263466527495935535347895925651075971462769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanP3_exact : (q11EdgeS003G025082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G025082E0AtanP3 = N3.frac (1385774548216760349856053263466527495935535347895925651075971462769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0cc11b1c72997c5
  have hBridge2 : q11EdgeS003G025082E0AtanP2 = N3.frac (124297307286728942464087146145645898530754721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71cfb91219427775
  have hBridge3 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge10 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124297307286728942464087146145645898530754721 : Int) * (11148870224678774260689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1385774548216760349856053263466527495935535347895925651075971462769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082E0AtanP2 * (q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (1385774548216760349856053263466527495935535347895925651075971462769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1385774548216760349856053263466527495935535347895925651075971462769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1385774548216760349856053263466527495935535347895925651075971462769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082E0AtanP2 * (q11EdgeS003G025082E0AtanDown ^ 2)) = q11EdgeS003G025082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0AtanDown ^ 2) 2 q11EdgeS003G025082E0AtanP2 q11EdgeS003G025082E0AtanP3 q11EdgeS003G025082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6483ac7588a998f0 : q11EdgeS003G025082E0AtanP4 = N3.frac (15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanP4_exact : (q11EdgeS003G025082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G025082E0AtanP4 = N3.frac (15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6483ac7588a998f0
  have hBridge2 : q11EdgeS003G025082E0AtanP3 = N3.frac (1385774548216760349856053263466527495935535347895925651075971462769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e0cc11b1c72997c5
  have hBridge3 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge10 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1385774548216760349856053263466527495935535347895925651075971462769 : Int) * (11148870224678774260689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082E0AtanP3 * (q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082E0AtanP3 * (q11EdgeS003G025082E0AtanDown ^ 2)) = q11EdgeS003G025082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0AtanDown ^ 2) 3 q11EdgeS003G025082E0AtanP3 q11EdgeS003G025082E0AtanP4 q11EdgeS003G025082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fa7c72f9518b18b : q11EdgeS003G025082E0AtanP5 = N3.frac (172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanP5_exact : (q11EdgeS003G025082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G025082E0AtanP5 = N3.frac (172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fa7c72f9518b18b
  have hBridge2 : q11EdgeS003G025082E0AtanP4 = N3.frac (15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6483ac7588a998f0
  have hBridge3 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge10 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15449820598731519856701439405012226961593868998008100000370195148663432197269489863787841 : Int) * (11148870224678774260689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082E0AtanP4 * (q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082E0AtanP4 * (q11EdgeS003G025082E0AtanDown ^ 2)) = q11EdgeS003G025082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0AtanDown ^ 2) 4 q11EdgeS003G025082E0AtanP4 q11EdgeS003G025082E0AtanP5 q11EdgeS003G025082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef467071aaefd99b : q11EdgeS003G025082E0AtanP6 = N3.frac (1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanP6_exact : (q11EdgeS003G025082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G025082E0AtanP6 = N3.frac (1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef467071aaefd99b
  have hBridge2 : q11EdgeS003G025082E0AtanP5 = N3.frac (172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6fa7c72f9518b18b
  have hBridge3 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105588210633 : Int) * (-105588210633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11148870224678774260689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082E0AtanDown ^ 2) = (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanDown) := pow_two q11EdgeS003G025082E0AtanDown
  have hBridge10 : (q11EdgeS003G025082E0AtanDown ^ 2) = N3.frac (11148870224678774260689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172248044849826634455325095362414936282383184049710572631139722961387852460125385282244953164935155087922482449 : Int) * (11148870224678774260689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082E0AtanP5 * (q11EdgeS003G025082E0AtanDown ^ 2)) = N3.frac (1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082E0AtanP5 * (q11EdgeS003G025082E0AtanDown ^ 2)) = q11EdgeS003G025082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082E0AtanDown ^ 2) 5 q11EdgeS003G025082E0AtanP5 q11EdgeS003G025082E0AtanP6 q11EdgeS003G025082E0AtanP5_exact hBridge19
def q11EdgeS003G025082E0AtanSeries : QI := ⟨((-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313 : Rat) / (5005 * 2 ^ 520)), ((-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G025082E0AtanShifted : QI := ⟨((244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711 : Rat) / (477313995361328125 * 2 ^ 520)), ((244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G025082E0AtanPositive : QI := ⟨((2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G025082E0AtanValue : QI := ⟨((1563017349695 : Rat) / 1099511627776), ((1563017349697 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f5f2b0a413261df3 : q11EdgeS003G025082E0AtanSeries.lo = N3.frac (-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed650d32c6f00288 : q11EdgeS003G025082E0AtanSeries.hi = N3.frac (-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanSeries_exact : atser q11EdgeS003G025082E0AtanRatio = q11EdgeS003G025082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082E0AtanRatio q11EdgeS003G025082E0AtanDown q11EdgeS003G025082E0AtanUp q11EdgeS003G025082E0AtanH0 q11EdgeS003G025082E0AtanP6 q11EdgeS003G025082E0AtanSeries
    q11EdgeS003G025082E0AtanDown_exact q11EdgeS003G025082E0AtanUp_exact q11EdgeS003G025082E0AtanH0_exact q11EdgeS003G025082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082E0AtanDown = N3.frac (-105588210633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082E0AtanUp = N3.frac (-13198526329) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G025082E0AtanH0 = N3.frac (991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_18300f35a9f716fe
  have hBridge7 : q11EdgeS003G025082E0AtanP6 = N3.frac (1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ef467071aaefd99b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-105588210633 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105588210632 rfl
  have hBridge11 : q11EdgeS003G025082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-105588210633 : Int) * (991126893010527448449953580732785538303653327457905465576215183293653158838785362878762644077801200028576113686078372181677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-104651315143226427713361748041485929907222437053036644740263339488542952427515474585520129305298883148117460310958197201664678819171541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanH0) = N3.frac (-104651315143226427713361748041485929907222437053036644740263339488542952427515474585520129305298883148117460310958197201664678819171541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G025082E0AtanDown) = N3.frac (105588210633) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-105588210633) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (105588210633 : Int) * (1920371098485366255739173201758222717655290757302855626913651103469954832960573372526755612462017211133291357169248838393261553147361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (202768548040398439479138365136516226251512528368952002906947856416258468089637352242806247036754393001213200459345080978658278161584277356089513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G025082E0AtanDown) * q11EdgeS003G025082E0AtanP6) = N3.frac (202768548040398439479138365136516226251512528368952002906947856416258468089637352242806247036754393001213200459345080978658278161584277356089513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (202768548040398439479138365136516226251512528368952002906947856416258468089637352242806247036754393001213200459345080978658278161584277356089513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (202768548040398439479138365136516226251512528368952002906947856416258468089637352242806247036754393001213200459345080978658278161584277356089513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G025082E0AtanDown) * q11EdgeS003G025082E0AtanP6) / (13 : Rat)) = N3.frac (202768548040398439479138365136516226251512528368952002906947856416258468089637352242806247036754393001213200459345080978658278161584277356089513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-104651315143226427713361748041485929907222437053036644740263339488542952427515474585520129305298883148117460310958197201664678819171541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (202768548040398439479138365136516226251512528368952002906947856416258468089637352242806247036754393001213200459345080978658278161584277356089513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanH0) - (((-q11EdgeS003G025082E0AtanDown) * q11EdgeS003G025082E0AtanP6) / (13 : Rat))) = N3.frac (-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-104651315143226427713361748041485929907222437053036644740263339488542952427515474585520129305298883148117460310958197201664678819171541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (202768548040398439479138365136516226251512528368952002906947856416258468089637352242806247036754393001213200459345080978658278161584277356089513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1644703800132482151603829952106250816125265952750381791070220698186545798386262360149126098689715276950505456410554343960832094319542376777740742959495315321303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanH0) + (((-q11EdgeS003G025082E0AtanDown) * q11EdgeS003G025082E0AtanP6) / (13 : Rat))) = N3.frac (-1644703800132482151603829952106250816125265952750381791070220698186545798386262360149126098689715276950505456410554343960832094319542376777740742959495315321303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13198526329 : Int) * 1099511627776 - (-105588210633 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G025082E0AtanUp - q11EdgeS003G025082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1644703800132482151603829952106250816125265952750381791070220698186545798386262360149126098689715276950505456410554343960832094319542376777740742959495315321303 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanH0) + (((-q11EdgeS003G025082E0AtanDown) * q11EdgeS003G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G025082E0AtanUp - q11EdgeS003G025082E0AtanDown)) = N3.frac (-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G025082E0AtanSeries.lo = N3.frac (-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5f2b0a413261df3
  have hBridge53 : q11EdgeS003G025082E0AtanSeries.hi = N3.frac (-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed650d32c6f00288
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanH0) - (((-q11EdgeS003G025082E0AtanDown) * q11EdgeS003G025082E0AtanP6) / (13 : Rat))) = q11EdgeS003G025082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G025082E0AtanDown * q11EdgeS003G025082E0AtanH0) + (((-q11EdgeS003G025082E0AtanDown) * q11EdgeS003G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G025082E0AtanUp - q11EdgeS003G025082E0AtanDown)) = q11EdgeS003G025082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_c1a63f2954bed1b6 : q11EdgeS003G025082E0AtanShifted.lo = N3.frac (244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0333c33733f44a80 : q11EdgeS003G025082E0AtanShifted.hi = N3.frac (244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanShifted_exact : atanS q11EdgeS003G025082E0AtanReduced = q11EdgeS003G025082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082E0AtanReduced q11EdgeS003G025082E0AtanRatio q11EdgeS003G025082E0AtanIndex q11EdgeS003G025082E0AtanSeries q11EdgeS003G025082E0AtanShifted
    q11EdgeS003G025082E0AtanIndex_exact q11EdgeS003G025082E0AtanRatio_exact q11EdgeS003G025082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G025082E0AtanSeries.lo = N3.frac (-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5f2b0a413261df3
  have hBridge9 : q11EdgeS003G025082E0AtanSeries.hi = N3.frac (-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed650d32c6f00288
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1644703800132638283385821058904649752666421070244595455717064791228784148235702879169555119450942237760723757293165278125185790031895943651925162853059504246313 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G025082E0AtanSeries.lo) = N3.frac (244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1644703800116857800109498410988185921990151155390110057366182517576495717803337374596333171761013144904672679094899410170569454171950659659465905091537332990423 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G025082E0AtanSeries.hi) = N3.frac (244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G025082E0AtanShifted.lo = N3.frac (244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1a63f2954bed1b6
  have hBridge21 : q11EdgeS003G025082E0AtanShifted.hi = N3.frac (244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0333c33733f44a80
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G025082E0AtanSeries.lo) = q11EdgeS003G025082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G025082E0AtanSeries.hi) = q11EdgeS003G025082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G025082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1d96402624efc27c : q11EdgeS003G025082E0AtanPositive.lo = N3.frac (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14210e5020cef0d2 : q11EdgeS003G025082E0AtanPositive.hi = N3.frac (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082E0AtanPositive_exact : atanP q11EdgeS003G025082E0AtanMagnitude = q11EdgeS003G025082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082E0AtanMagnitude q11EdgeS003G025082E0AtanReduced q11EdgeS003G025082E0AtanShifted q11EdgeS003G025082E0AtanPositive
    q11EdgeS003G025082E0AtanReduced_exact q11EdgeS003G025082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082E0AtanMagnitude = N3.frac (12013310010838903095961) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (12013310010838903095961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10207009341188903095960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082E0AtanShifted.lo = N3.frac (244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1a63f2954bed1b6
  have hBridge24 : q11EdgeS003G025082E0AtanShifted.hi = N3.frac (244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0333c33733f44a80
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (244505205708001619328851959150128056464492832557139077675284856346608058925289244584722050837696219660478536352875808565702339327935189889857189466912049471181341158639205337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082E0AtanShifted.hi) = N3.frac (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (244505205706496675165464568993819163995110133701368225452526010318327259631162276755356740996269908034337513747001132051813245557101254563573252650557226067043545423127708711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082E0AtanShifted.lo) = N3.frac (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082E0AtanPositive.lo = N3.frac (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d96402624efc27c
  have hBridge46 : q11EdgeS003G025082E0AtanPositive.hi = N3.frac (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14210e5020cef0d2
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082E0AtanShifted.hi) = q11EdgeS003G025082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082E0AtanShifted.lo) = q11EdgeS003G025082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082E0AtanValue_exact : atanI q11EdgeS003G025082E0AtanArgument = q11EdgeS003G025082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082E0AtanArgument q11EdgeS003G025082E0AtanMagnitude q11EdgeS003G025082E0AtanPositive q11EdgeS003G025082E0AtanValue
    q11EdgeS003G025082E0AtanMagnitude_exact q11EdgeS003G025082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082E0AtanArgument = N3.frac (12013310010838903095961) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (12013310010838903095961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12013310010838903095961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082E0AtanPositive.lo = N3.frac (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d96402624efc27c
  have hBridge10 : q11EdgeS003G025082E0AtanPositive.hi = N3.frac (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14210e5020cef0d2
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1563017349695 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 239317937794111928853872076613169456333515264283562757054004823358436837637618764382695735066853810394202889683736249925296819736068471228340443704963665430328577462766665728 rfl
  have hInt13 : (2328980680787609150668144555057138438749888591213074984312246513283682735984122050149567498906735708282485555424663424146545351278701709599821007419600722100316983256043684903 : Int) * 1099511627776 < ((1563017349695 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1399014061457907077087729366649043919350914079760991170082382506373678127462920850336380946142261220259815895722107565614816417165147167994850484353519022569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G025082E0AtanPositive.lo) = N3.frac (1563017349695) 1099511627776 := root129_rdn_cert (1563017349695 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1563017349697 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 255689554346978192423339226612373633837043980396469010816428755785928723790615222861174103850607552034652474335668661776614558453876826760076163496445307779257458715938258943 rfl
  have hInt17 : (2328980680789114094839723605209707426248979297285156903413427506032186304913930954627593383573664717982221961436583675813704538976564864003805510420461623700570733631847594969 : Int) * 1099511627776 ≤ (1563017349697 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1382642444905040813518262216649839741847385363648084916319958573946186241309924391857902577358507478619366311070175153763498678447338812463114764562037380220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G025082E0AtanPositive.hi) = N3.frac (1563017349697) 1099511627776 := root129_rup_cert (1563017349697 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082E0AtanValue.lo = N3.frac (1563017349695) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G025082E0AtanValue.hi = N3.frac (1563017349697) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1563017349695 : Int) * 1099511627776 = (1563017349695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082E0AtanPositive.lo) = q11EdgeS003G025082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1563017349697 : Int) * 1099511627776 = (1563017349697 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082E0AtanPositive.hi) = q11EdgeS003G025082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082E0 : EV := ⟨⟨((49564641505 : Rat) / 274877906944), ((99129283389 : Rat) / 549755813888)⟩, ⟨((1898137597199 : Rat) / 2199023255552), ((474534399461 : Rat) / 549755813888)⟩, ⟨((1563017349695 : Rat) / 1099511627776), ((1563017349697 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G025082E0AtU_exact : edge q11EdgeS003G025082E0U q11EdgeS003G025082Y = q11EdgeS003G025082E0 := by
  refine q11Edge082_exact q11EdgeS003G025082E0U q11EdgeS003G025082Y q11EdgeS003G025082E0LogArgument q11EdgeS003G025082E0AtanArgument q11EdgeS003G025082E0LogValue q11EdgeS003G025082E0AtanValue q11EdgeS003G025082E0
    q11EdgeS003G025082E0LogArgument_exact q11EdgeS003G025082E0AtanArgument_exact q11EdgeS003G025082E0LogValue_exact q11EdgeS003G025082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082E0U = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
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
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (12013310010838903095961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12013310010838903095961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082E0LogValue.lo = N3.frac (1898137597199) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082E0LogValue.hi = N3.frac (474534399461) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1898137597199 : Int) * (2199023255552 : Int) = (1898137597199 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.lo) = N3.frac (1898137597199) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (474534399461 : Int) * (549755813888 : Int) = (474534399461 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.hi) = N3.frac (474534399461) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082E0AtanValue.lo = N3.frac (1563017349695) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G025082E0AtanValue.hi = N3.frac (1563017349697) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1898137597199 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-300885658353 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.lo) - (1 : Rat)) = N3.frac (-300885658353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12013310010838903095961 : Int) * (-300885658353 : Int) * (11268749572109313630540545392640000 : Int) = (-3614632691609948923852595420212233 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3614632691609948923852595420212233) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (1563017349695 : Int) * (8803710603210401273859801088 : Int) = (4411373883482260505088671875 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082E0AtanValue.lo) = N3.frac (4411373883482260505088671875) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3614632691609948923852595420212233 : Int) * 8803710603210401273859801088 + (4411373883482260505088671875 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (2031925879247344522660904579787767 : Int) * 11268749572109313630540545392640000 * 8803710603210401273859801088 := rfl
  have hBridge57 : ((q11EdgeS003G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082E0AtanValue.lo)) = N3.frac (2031925879247344522660904579787767) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((474534399461 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-75221414427 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.hi) - (1 : Rat)) = N3.frac (-75221414427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2817187393027328407635136348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12013310010838903095961 : Int) * (-75221414427 : Int) * (2817187393027328407635136348160000 : Int) = (-903658170965340991715375730829347 : Int) * 5124434015719686445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.hi) - (1 : Rat))) = N3.frac (-903658170965340991715375730829347) (2817187393027328407635136348160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (1563017349697 : Int) * (8803710603210401273859801088 : Int) = (4411373883487905194681328125 : Int) * 1024886803143937289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082E0AtanValue.hi) = N3.frac (4411373883487905194681328125) (8803710603210401273859801088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2817187393027328407635136348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8803710603210401273859801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2817187393027328407635136348160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-903658170965340991715375730829347 : Int) * 8803710603210401273859801088 + (4411373883487905194681328125 : Int) * 2817187393027328407635136348160000) * (2817187393027328407635136348160000 : Int) = (507981471750788670582649269170653 : Int) * 2817187393027328407635136348160000 * 8803710603210401273859801088 := rfl
  have hBridge77 : ((q11EdgeS003G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082E0AtanValue.hi)) = N3.frac (507981471750788670582649269170653) (2817187393027328407635136348160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (198258566020 : Int) * 11268749572109313630540545392640000 ≤ (2031925879247344522660904579787767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6546686758960306385536700689416192 rfl
  have hInt80 : (2031925879247344522660904579787767 : Int) * 1099511627776 < ((198258566020 : Int)+1) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4722062813149007245003844703223807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082E0AtanValue.lo))) = N3.frac (198258566020) 1099511627776 := root129_rdn_cert (198258566020 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2817187393027328407635136348160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((198258566778 : Int)-1) * 2817187393027328407635136348160000 < (507981471750788670582649269170653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926678513067987955142172478537727 rfl
  have hInt84 : (507981471750788670582649269170653 : Int) * 1099511627776 ≤ (198258566778 : Int) * 2817187393027328407635136348160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1890508879959340452492963869622272 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082E0AtanValue.hi))) = N3.frac (198258566778) 1099511627776 := root129_rup_cert (198258566778 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082E0.g.lo = N3.frac (49564641505) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (198258566020 : Int) * 274877906944 = (49564641505 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082E0AtanValue.lo))) = q11EdgeS003G025082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082E0.g.hi = N3.frac (99129283389) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (198258566778 : Int) * 549755813888 = (99129283389 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082E0AtanValue.hi))) = q11EdgeS003G025082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082E0.l.lo = N3.frac (1898137597199) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1898137597199 : Int) * 2199023255552 = (1898137597199 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.lo) = q11EdgeS003G025082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082E0.l.hi = N3.frac (474534399461) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (474534399461 : Int) * 549755813888 = (474534399461 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082E0LogValue.hi) = q11EdgeS003G025082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082E0.a.lo = N3.frac (1563017349695) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1563017349695 : Int) * 1099511627776 = (1563017349695 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G025082E0AtanValue.lo = q11EdgeS003G025082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082E0.a.hi = N3.frac (1563017349697) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1563017349697 : Int) * 1099511627776 = (1563017349697 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G025082E0AtanValue.hi = q11EdgeS003G025082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082E0_exact : edge (q11EdgeS003G025082X) q11EdgeS003G025082Y = q11EdgeS003G025082E0 := by
  rw [q11EdgeS003G025082E0U_exact]
  exact q11EdgeS003G025082E0AtU_exact

end Li2Lean.P0.Q11Data
end
