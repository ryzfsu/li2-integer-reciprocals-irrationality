/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082F02U : Rat := ((29639624229782168275061 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082F02LogArgument : Rat := ((935501307424644121334540591316449900154553721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082F02AtanArgument : Rat := ((29639624229782168275061 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082F02U_exact : q11EdgeS004G039082X + frequencyEdge 2 = q11EdgeS004G039082F02U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 2 + (5 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (29639624229782168275061 : Int) * 7173642109874103445000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G039082X + frequencyEdge 2) = N3.frac (29639624229782168275061) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082F02U = N3.frac (29639624229782168275061) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29639624229782168275061 : Int) * 7173642109874103445000 = (29639624229782168275061 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X + frequencyEdge 2) = q11EdgeS004G039082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082F02LogArgument_exact : q11EdgeS004G039082F02U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082F02LogArgument := by
  have hBridge1 : q11EdgeS004G039082F02U = N3.frac (29639624229782168275061) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29639624229782168275061 : Int) * (29639624229782168275061 : Int) * (51461141120558978443111987842560868025000000 : Int) = (878507324482690191954918091316449900154553721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082F02U * q11EdgeS004G039082F02U) = N3.frac (878507324482690191954918091316449900154553721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02U ^ 2) = (q11EdgeS004G039082F02U * q11EdgeS004G039082F02U) := pow_two q11EdgeS004G039082F02U
  have hBridge8 : (q11EdgeS004G039082F02U ^ 2) = N3.frac (878507324482690191954918091316449900154553721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((878507324482690191954918091316449900154553721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (935501307424644121334540591316449900154553721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082F02U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (935501307424644121334540591316449900154553721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082F02LogArgument = N3.frac (935501307424644121334540591316449900154553721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (935501307424644121334540591316449900154553721 : Int) * 51461141120558978443111987842560868025000000 = (935501307424644121334540591316449900154553721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082F02U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082F02AtanArgument_exact : q11EdgeS004G039082F02U / q11EdgeS004G039082Y = q11EdgeS004G039082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G039082F02U = N3.frac (29639624229782168275061) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29639624229782168275061 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (29639624229782168275061 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082F02U / q11EdgeS004G039082Y) = N3.frac (29639624229782168275061) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082F02AtanArgument = N3.frac (29639624229782168275061) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29639624229782168275061 : Int) * 7549435935350000000000 = (29639624229782168275061 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082F02U / q11EdgeS004G039082Y) = q11EdgeS004G039082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082F02LogK : Int := 4
def q11EdgeS004G039082F02LogDown : Rat := ((312309244083 : Rat) / 274877906944)
def q11EdgeS004G039082F02LogUp : Rat := ((1249236976333 : Rat) / 1099511627776)
def q11EdgeS004G039082F02LogY : Rat := ((37431337139 : Rat) / 587187151027)
theorem q11EdgeS004G039082F02LogK_exact : logRed q11EdgeS004G039082F02LogArgument = q11EdgeS004G039082F02LogK := by
  have hBridge1 : q11EdgeS004G039082F02LogArgument = N3.frac (935501307424644121334540591316449900154553721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10739459288374540180518549402266021727203319 : Int) * 935501307424644121334540591316449900154553721 + (195230381342911638157389069421755698481974395 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082F02LogArgument.num = (935501307424644121334540591316449900154553721 : Int) ∧ q11EdgeS004G039082F02LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (-10739459288374540180518549402266021727203319) (195230381342911638157389069421755698481974395) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 935501307424644121334540591316449900154553721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (935501307424644121334540591316449900154553721 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 935501307424644121334540591316449900154553721 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (823378257928943655089791805480973888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (935501307424644121334540591316449900154553721 : Int) * 1 * (823378257928943655089791805480973888400000000 : Int) = (935501307424644121334540591316449900154553721 : Int) * 51461141120558978443111987842560868025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082F02LogArgument / pow2z (4 : Int)) = N3.frac (935501307424644121334540591316449900154553721) (823378257928943655089791805480973888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (823378257928943655089791805480973888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823378257928943655089791805480973888399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (935501307424644121334540591316449900154553721 : Int) * 3 ≤ (4 : Int) * 823378257928943655089791805480973888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487009109441842256355545447974545853136338837 rfl
  have hBridge42 : (q11EdgeS004G039082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (823378257928943655089791805480973888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823378257928943655089791805480973888399999999 rfl
  have hInt45 : (2 : Int) * 823378257928943655089791805480973888400000000 ≤ (935501307424644121334540591316449900154553721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1159747406416045053824038162987401923663661163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G039082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 145 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G039082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 935501307424644121334540591316449900154553721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G039082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G039082F02LogDown_exact : rdn (q11EdgeS004G039082F02LogArgument / pow2z q11EdgeS004G039082F02LogK) = q11EdgeS004G039082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogArgument = N3.frac (935501307424644121334540591316449900154553721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823378257928943655089791805480973888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (935501307424644121334540591316449900154553721 : Int) * 1 * (823378257928943655089791805480973888400000000 : Int) = (935501307424644121334540591316449900154553721 : Int) * 51461141120558978443111987842560868025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F02LogArgument / pow2z q11EdgeS004G039082F02LogK) = N3.frac (935501307424644121334540591316449900154553721) (823378257928943655089791805480973888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823378257928943655089791805480973888400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1249236976332 : Int) * 823378257928943655089791805480973888400000000 ≤ (935501307424644121334540591316449900154553721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 383476114882157973052475145025226406747754496 rfl
  have hInt18 : (935501307424644121334540591316449900154553721 : Int) * 1099511627776 < ((1249236976332 : Int)+1) * 823378257928943655089791805480973888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439902143046785682037316660455747481652245503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082F02LogArgument / pow2z q11EdgeS004G039082F02LogK)) = N3.frac (1249236976332) 1099511627776 := root129_rdn_cert (1249236976332 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F02LogDown = N3.frac (312309244083) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1249236976332 : Int) * 274877906944 = (312309244083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082F02LogArgument / pow2z q11EdgeS004G039082F02LogK)) = q11EdgeS004G039082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F02LogUp_exact : rup (q11EdgeS004G039082F02LogArgument / pow2z q11EdgeS004G039082F02LogK) = q11EdgeS004G039082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G039082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G039082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogArgument = N3.frac (935501307424644121334540591316449900154553721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (823378257928943655089791805480973888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (935501307424644121334540591316449900154553721 : Int) * 1 * (823378257928943655089791805480973888400000000 : Int) = (935501307424644121334540591316449900154553721 : Int) * 51461141120558978443111987842560868025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F02LogArgument / pow2z q11EdgeS004G039082F02LogK) = N3.frac (935501307424644121334540591316449900154553721) (823378257928943655089791805480973888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (823378257928943655089791805480973888400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1249236976333 : Int)-1) * 823378257928943655089791805480973888400000000 < (935501307424644121334540591316449900154553721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383476114882157973052475145025226406747754495 rfl
  have hInt18 : (935501307424644121334540591316449900154553721 : Int) * 1099511627776 ≤ (1249236976333 : Int) * 823378257928943655089791805480973888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439902143046785682037316660455747481652245504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082F02LogArgument / pow2z q11EdgeS004G039082F02LogK)) = N3.frac (1249236976333) 1099511627776 := root129_rup_cert (1249236976333 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082F02LogUp = N3.frac (1249236976333) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1249236976333 : Int) * 1099511627776 = (1249236976333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082F02LogArgument / pow2z q11EdgeS004G039082F02LogK)) = q11EdgeS004G039082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082F02LogY_exact : logCoordinate q11EdgeS004G039082F02LogDown = q11EdgeS004G039082F02LogY := by
  have hBridge1 : q11EdgeS004G039082F02LogDown = N3.frac (312309244083) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((312309244083 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (37431337139 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082F02LogDown - (1 : Rat)) = N3.frac (37431337139) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((312309244083 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (587187151027 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082F02LogDown + (1 : Rat)) = N3.frac (587187151027) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37431337139 : Int) * 274877906944 * (587187151027 : Int) = (37431337139 : Int) * 274877906944 * (587187151027 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082F02LogDown - (1 : Rat)) / (q11EdgeS004G039082F02LogDown + (1 : Rat))) = N3.frac (37431337139) (587187151027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082F02LogDown = ((q11EdgeS004G039082F02LogDown - (1 : Rat)) / (q11EdgeS004G039082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082F02LogDown = N3.frac (37431337139) (587187151027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt23 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37431337139 : Int) * 587187151027 = (37431337139 : Int) * 587187151027 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082F02LogDown = q11EdgeS004G039082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082F02LogH0 : Rat := ((2415238091774727190035525015389891616598264182447430525039844589731822643865444890909309788304664737382974477599392515796 : Rat) / 2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255)
def q11EdgeS004G039082F02LogH1 : Rat := ((2337528831465485334464117312997543084309058442800066988623834429718268570835813391042549558126821 : Rat) / 6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095)
def q11EdgeS004G039082F02LogH2 : Rat := ((4069651369931287951282202496215134047372865539515451108980492359082827936 : Rat) / 20289178405700340386277286170177137239532174836894777385377746424250432055)
def q11EdgeS004G039082F02LogH3 : Rat := ((11806370191776251915436311441291966360350982403935 : Rat) / 82383342671983088717418471471964751394102514964613)
def q11EdgeS004G039082F02LogH4 : Rat := ((3805286198643375305049908 : Rat) / 34134086282789285808318171)
def q11EdgeS004G039082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F02LogP1 : Rat := ((1401105000013480705321 : Rat) / 344788750331204907154729)
def q11EdgeS004G039082F02LogP2 : Rat := ((1963095221062775767257741139415951637713041 : Rat) / 118879282354953951973186827520872657134347063441)
def q11EdgeS004G039082F02LogP3 : Rat := ((2750502529733624349575868031702088207914495532379796856079791161 : Rat) / 40988239203435031083388456909448762100064999670494499768439891766162489)
def q11EdgeS004G039082F02LogP4 : Rat := ((3853742846959508458400500609039896866818199400086239568274058849903558911904661467681 : Rat) / 14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481)
def q11EdgeS004G039082F02LogP5 : Rat := ((5399498371641153270310006140175548835292661148851638019299006802501038757188342752635737645092070926230601 : Rat) / 4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649)
def q11EdgeS004G039082F02LogP6 : Rat := ((7565264166071067099227014883424307001966131192019799416771509175704547929582863921713751312371354410343278904175146261373727921 : Rat) / 1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121)
theorem q11EdgeS004G039082F02LogH6_exact : hsum (q11EdgeS004G039082F02LogY ^ 2) 6 0 = q11EdgeS004G039082F02LogH6 := by
  have hBridge1 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt2 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge6 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge8 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082F02LogH5_exact : hsum (q11EdgeS004G039082F02LogY ^ 2) 5 1 = q11EdgeS004G039082F02LogH5 := by
  have hBridge1 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt2 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge6 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge8 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1401105000013480705321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 344788750331204907154729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH6)) = q11EdgeS004G039082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 5 0 q11EdgeS004G039082F02LogH6 q11EdgeS004G039082F02LogH5 q11EdgeS004G039082F02LogH6_exact hBridge32
theorem q11EdgeS004G039082F02LogH4_exact : hsum (q11EdgeS004G039082F02LogY ^ 2) 4 2 = q11EdgeS004G039082F02LogH4 := by
  have hBridge1 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt2 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge6 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge8 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogH4 = N3.frac (3805286198643375305049908) (34134086282789285808318171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3792676253643253978702019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1401105000013480705321 : Int) * (1 : Int) * (3792676253643253978702019 : Int) = (1401105000013480705321 : Int) * 344788750331204907154729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH5) = N3.frac (1401105000013480705321) (3792676253643253978702019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3792676253643253978702019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34134086282789285808318171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3792676253643253978702019 + (1401105000013480705321 : Int) * 9) * (34134086282789285808318171 : Int) = (3805286198643375305049908 : Int) * 9 * 3792676253643253978702019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH5)) = N3.frac (3805286198643375305049908) (34134086282789285808318171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34134086282789285808318171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34134086282789285808318171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3805286198643375305049908 : Int) * 34134086282789285808318171 = (3805286198643375305049908 : Int) * 34134086282789285808318171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH5)) = q11EdgeS004G039082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 4 1 q11EdgeS004G039082F02LogH5 q11EdgeS004G039082F02LogH4 q11EdgeS004G039082F02LogH5_exact hBridge32
theorem q11EdgeS004G039082F02LogH3_exact : hsum (q11EdgeS004G039082F02LogY ^ 2) 3 3 = q11EdgeS004G039082F02LogH3 := by
  have hBridge1 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt2 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge6 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge8 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogH3 = N3.frac (11806370191776251915436311441291966360350982403935) (82383342671983088717418471471964751394102514964613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F02LogH4 = N3.frac (3805286198643375305049908) (34134086282789285808318171) := rfl
  have hInt19 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34134086282789285808318171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11769048953140441245345495924566393056300359280659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1401105000013480705321 : Int) * (3805286198643375305049908 : Int) * (11769048953140441245345495924566393056300359280659 : Int) = (5331605519401524298687930960796186292946160468 : Int) * 344788750331204907154729 * 34134086282789285808318171 := rfl
  have hBridge23 : ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH4) = N3.frac (5331605519401524298687930960796186292946160468) (11769048953140441245345495924566393056300359280659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11769048953140441245345495924566393056300359280659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82383342671983088717418471471964751394102514964613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11769048953140441245345495924566393056300359280659 + (5331605519401524298687930960796186292946160468 : Int) * 7) * (82383342671983088717418471471964751394102514964613 : Int) = (11806370191776251915436311441291966360350982403935 : Int) * 7 * 11769048953140441245345495924566393056300359280659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH4)) = N3.frac (11806370191776251915436311441291966360350982403935) (82383342671983088717418471471964751394102514964613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82383342671983088717418471471964751394102514964613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82383342671983088717418471471964751394102514964613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11806370191776251915436311441291966360350982403935 : Int) * 82383342671983088717418471471964751394102514964613 = (11806370191776251915436311441291966360350982403935 : Int) * 82383342671983088717418471471964751394102514964613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH4)) = q11EdgeS004G039082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 3 2 q11EdgeS004G039082F02LogH4 q11EdgeS004G039082F02LogH3 q11EdgeS004G039082F02LogH4_exact hBridge32
theorem q11EdgeS004G039082F02LogH2_exact : hsum (q11EdgeS004G039082F02LogY ^ 2) 2 4 = q11EdgeS004G039082F02LogH2 := by
  have hBridge1 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt2 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge6 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge8 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogH2 = N3.frac (4069651369931287951282202496215134047372865539515451108980492359082827936) (20289178405700340386277286170177137239532174836894777385377746424250432055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F02LogH3 = N3.frac (11806370191776251915436311441291966360350982403935) (82383342671983088717418471471964751394102514964613) := rfl
  have hInt19 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82383342671983088717418471471964751394102514964613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4057835681140068077255457234035427447906434967378955477075549284850086411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1401105000013480705321 : Int) * (11806370191776251915436311441291966360350982403935 : Int) * (4057835681140068077255457234035427447906434967378955477075549284850086411 : Int) = (2363137758243974805349052435941319893286114427299126380988614846548305 : Int) * 344788750331204907154729 * 82383342671983088717418471471964751394102514964613 := rfl
  have hBridge23 : ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH3) = N3.frac (2363137758243974805349052435941319893286114427299126380988614846548305) (4057835681140068077255457234035427447906434967378955477075549284850086411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4057835681140068077255457234035427447906434967378955477075549284850086411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20289178405700340386277286170177137239532174836894777385377746424250432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4057835681140068077255457234035427447906434967378955477075549284850086411 + (2363137758243974805349052435941319893286114427299126380988614846548305 : Int) * 5) * (20289178405700340386277286170177137239532174836894777385377746424250432055 : Int) = (4069651369931287951282202496215134047372865539515451108980492359082827936 : Int) * 5 * 4057835681140068077255457234035427447906434967378955477075549284850086411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH3)) = N3.frac (4069651369931287951282202496215134047372865539515451108980492359082827936) (20289178405700340386277286170177137239532174836894777385377746424250432055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20289178405700340386277286170177137239532174836894777385377746424250432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20289178405700340386277286170177137239532174836894777385377746424250432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4069651369931287951282202496215134047372865539515451108980492359082827936 : Int) * 20289178405700340386277286170177137239532174836894777385377746424250432055 = (4069651369931287951282202496215134047372865539515451108980492359082827936 : Int) * 20289178405700340386277286170177137239532174836894777385377746424250432055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH3)) = q11EdgeS004G039082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 2 3 q11EdgeS004G039082F02LogH3 q11EdgeS004G039082F02LogH2 q11EdgeS004G039082F02LogH3_exact hBridge32
theorem q11EdgeS004G039082F02LogH1_exact : hsum (q11EdgeS004G039082F02LogY ^ 2) 1 5 = q11EdgeS004G039082F02LogH1 := by
  have hBridge1 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt2 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge6 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge8 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogH1 = N3.frac (2337528831465485334464117312997543084309058442800066988623834429718268570835813391042549558126821) (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F02LogH2 = N3.frac (4069651369931287951282202496215134047372865539515451108980492359082827936) (20289178405700340386277286170177137239532174836894777385377746424250432055) := rfl
  have hInt19 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20289178405700340386277286170177137239532174836894777385377746424250432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1401105000013480705321 : Int) * (4069651369931287951282202496215134047372865539515451108980492359082827936 : Int) * (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 : Int) = (5702008882722438975858497981348738565407685611655943780597676224299294309499567721236562647456 : Int) * 344788750331204907154729 * 20289178405700340386277286170177137239532174836894777385377746424250432055 := rfl
  have hBridge23 : ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH2) = N3.frac (5702008882722438975858497981348738565407685611655943780597676224299294309499567721236562647456) (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 + (5702008882722438975858497981348738565407685611655943780597676224299294309499567721236562647456 : Int) * 3) * (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 : Int) = (2337528831465485334464117312997543084309058442800066988623834429718268570835813391042549558126821 : Int) * 3 * 6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH2)) = N3.frac (2337528831465485334464117312997543084309058442800066988623834429718268570835813391042549558126821) (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2337528831465485334464117312997543084309058442800066988623834429718268570835813391042549558126821 : Int) * 6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 = (2337528831465485334464117312997543084309058442800066988623834429718268570835813391042549558126821 : Int) * 6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH2)) = q11EdgeS004G039082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 1 4 q11EdgeS004G039082F02LogH2 q11EdgeS004G039082F02LogH1 q11EdgeS004G039082F02LogH2_exact hBridge32
theorem q11EdgeS004G039082F02LogH0_exact : hsum (q11EdgeS004G039082F02LogY ^ 2) 0 6 = q11EdgeS004G039082F02LogH0 := by
  have hBridge1 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt2 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge6 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge8 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082F02LogH0 = N3.frac (2415238091774727190035525015389891616598264182447430525039844589731822643865444890909309788304664737382974477599392515796) (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082F02LogH1 = N3.frac (2337528831465485334464117312997543084309058442800066988623834429718268570835813391042549558126821) (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095) := rfl
  have hInt19 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1401105000013480705321 : Int) * (2337528831465485334464117312997543084309058442800066988623834429718268570835813391042549558126821 : Int) * (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 : Int) = (3275123333441960366900674768203580494085737531015959733854152375843112457205038384910444813637269888770646434647514541 : Int) * 344788750331204907154729 * 6995480467748288686464776445048583037230952271565233134529710260481907829578941469963938986438095 := rfl
  have hBridge23 : ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH1) = N3.frac (3275123333441960366900674768203580494085737531015959733854152375843112457205038384910444813637269888770646434647514541) (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 + (3275123333441960366900674768203580494085737531015959733854152375843112457205038384910444813637269888770646434647514541 : Int) * 1) * (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 : Int) = (2415238091774727190035525015389891616598264182447430525039844589731822643865444890909309788304664737382974477599392515796 : Int) * 1 * 2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH1)) = N3.frac (2415238091774727190035525015389891616598264182447430525039844589731822643865444890909309788304664737382974477599392515796) (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2415238091774727190035525015389891616598264182447430525039844589731822643865444890909309788304664737382974477599392515796 : Int) * 2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 = (2415238091774727190035525015389891616598264182447430525039844589731822643865444890909309788304664737382974477599392515796 : Int) * 2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082F02LogY ^ 2) * q11EdgeS004G039082F02LogH1)) = q11EdgeS004G039082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 0 5 q11EdgeS004G039082F02LogH1 q11EdgeS004G039082F02LogH0 q11EdgeS004G039082F02LogH1_exact hBridge32
theorem q11EdgeS004G039082F02LogP0_exact : (q11EdgeS004G039082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F02LogP0 := by
  have hBridge1 : q11EdgeS004G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082F02LogP1_exact : (q11EdgeS004G039082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F02LogP1 := by
  have hBridge1 : q11EdgeS004G039082F02LogP1 = N3.frac (1401105000013480705321) (344788750331204907154729) := rfl
  have hBridge2 : q11EdgeS004G039082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt4 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge8 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge10 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1401105000013480705321 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 1 * 344788750331204907154729 := rfl
  have hBridge15 : (q11EdgeS004G039082F02LogP0 * (q11EdgeS004G039082F02LogY ^ 2)) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1401105000013480705321 : Int) * 344788750331204907154729 = (1401105000013480705321 : Int) * 344788750331204907154729 := rfl
  have hBridge19 : (q11EdgeS004G039082F02LogP0 * (q11EdgeS004G039082F02LogY ^ 2)) = q11EdgeS004G039082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 0 q11EdgeS004G039082F02LogP0 q11EdgeS004G039082F02LogP1 q11EdgeS004G039082F02LogP0_exact hBridge19
theorem q11EdgeS004G039082F02LogP2_exact : (q11EdgeS004G039082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F02LogP2 := by
  have hBridge1 : q11EdgeS004G039082F02LogP2 = N3.frac (1963095221062775767257741139415951637713041) (118879282354953951973186827520872657134347063441) := rfl
  have hBridge2 : q11EdgeS004G039082F02LogP1 = N3.frac (1401105000013480705321) (344788750331204907154729) := rfl
  have hBridge3 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt4 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge8 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge10 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge9.trans hBridge8
  have hInt11 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118879282354953951973186827520872657134347063441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1401105000013480705321 : Int) * (1401105000013480705321 : Int) * (118879282354953951973186827520872657134347063441 : Int) = (1963095221062775767257741139415951637713041 : Int) * 344788750331204907154729 * 344788750331204907154729 := rfl
  have hBridge15 : (q11EdgeS004G039082F02LogP1 * (q11EdgeS004G039082F02LogY ^ 2)) = N3.frac (1963095221062775767257741139415951637713041) (118879282354953951973186827520872657134347063441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118879282354953951973186827520872657134347063441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118879282354953951973186827520872657134347063441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1963095221062775767257741139415951637713041 : Int) * 118879282354953951973186827520872657134347063441 = (1963095221062775767257741139415951637713041 : Int) * 118879282354953951973186827520872657134347063441 := rfl
  have hBridge19 : (q11EdgeS004G039082F02LogP1 * (q11EdgeS004G039082F02LogY ^ 2)) = q11EdgeS004G039082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 1 q11EdgeS004G039082F02LogP1 q11EdgeS004G039082F02LogP2 q11EdgeS004G039082F02LogP1_exact hBridge19
theorem q11EdgeS004G039082F02LogP3_exact : (q11EdgeS004G039082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F02LogP3 := by
  have hBridge1 : q11EdgeS004G039082F02LogP3 = N3.frac (2750502529733624349575868031702088207914495532379796856079791161) (40988239203435031083388456909448762100064999670494499768439891766162489) := rfl
  have hBridge2 : q11EdgeS004G039082F02LogP2 = N3.frac (1963095221062775767257741139415951637713041) (118879282354953951973186827520872657134347063441) := rfl
  have hBridge3 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt4 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge8 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge10 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge9.trans hBridge8
  have hInt11 : (118879282354953951973186827520872657134347063441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40988239203435031083388456909448762100064999670494499768439891766162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1963095221062775767257741139415951637713041 : Int) * (1401105000013480705321 : Int) * (40988239203435031083388456909448762100064999670494499768439891766162489 : Int) = (2750502529733624349575868031702088207914495532379796856079791161 : Int) * 118879282354953951973186827520872657134347063441 * 344788750331204907154729 := rfl
  have hBridge15 : (q11EdgeS004G039082F02LogP2 * (q11EdgeS004G039082F02LogY ^ 2)) = N3.frac (2750502529733624349575868031702088207914495532379796856079791161) (40988239203435031083388456909448762100064999670494499768439891766162489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40988239203435031083388456909448762100064999670494499768439891766162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40988239203435031083388456909448762100064999670494499768439891766162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2750502529733624349575868031702088207914495532379796856079791161 : Int) * 40988239203435031083388456909448762100064999670494499768439891766162489 = (2750502529733624349575868031702088207914495532379796856079791161 : Int) * 40988239203435031083388456909448762100064999670494499768439891766162489 := rfl
  have hBridge19 : (q11EdgeS004G039082F02LogP2 * (q11EdgeS004G039082F02LogY ^ 2)) = q11EdgeS004G039082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 2 q11EdgeS004G039082F02LogP2 q11EdgeS004G039082F02LogP3 q11EdgeS004G039082F02LogP2_exact hBridge19
theorem q11EdgeS004G039082F02LogP4_exact : (q11EdgeS004G039082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F02LogP4 := by
  have hBridge1 : q11EdgeS004G039082F02LogP4 = N3.frac (3853742846959508458400500609039896866818199400086239568274058849903558911904661467681) (14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481) := rfl
  have hBridge2 : q11EdgeS004G039082F02LogP3 = N3.frac (2750502529733624349575868031702088207914495532379796856079791161) (40988239203435031083388456909448762100064999670494499768439891766162489) := rfl
  have hBridge3 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt4 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge8 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge10 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge9.trans hBridge8
  have hInt11 : (40988239203435031083388456909448762100064999670494499768439891766162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2750502529733624349575868031702088207914495532379796856079791161 : Int) * (1401105000013480705321 : Int) * (14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481 : Int) = (3853742846959508458400500609039896866818199400086239568274058849903558911904661467681 : Int) * 40988239203435031083388456909448762100064999670494499768439891766162489 * 344788750331204907154729 := rfl
  have hBridge15 : (q11EdgeS004G039082F02LogP3 * (q11EdgeS004G039082F02LogY ^ 2)) = N3.frac (3853742846959508458400500609039896866818199400086239568274058849903558911904661467681) (14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3853742846959508458400500609039896866818199400086239568274058849903558911904661467681 : Int) * 14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481 = (3853742846959508458400500609039896866818199400086239568274058849903558911904661467681 : Int) * 14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481 := rfl
  have hBridge19 : (q11EdgeS004G039082F02LogP3 * (q11EdgeS004G039082F02LogY ^ 2)) = q11EdgeS004G039082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 3 q11EdgeS004G039082F02LogP3 q11EdgeS004G039082F02LogP4 q11EdgeS004G039082F02LogP3_exact hBridge19
theorem q11EdgeS004G039082F02LogP5_exact : (q11EdgeS004G039082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F02LogP5 := by
  have hBridge1 : q11EdgeS004G039082F02LogP5 = N3.frac (5399498371641153270310006140175548835292661148851638019299006802501038757188342752635737645092070926230601) (4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649) := rfl
  have hBridge2 : q11EdgeS004G039082F02LogP4 = N3.frac (3853742846959508458400500609039896866818199400086239568274058849903558911904661467681) (14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481) := rfl
  have hBridge3 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt4 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge8 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge10 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge9.trans hBridge8
  have hInt11 : (14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3853742846959508458400500609039896866818199400086239568274058849903558911904661467681 : Int) * (1401105000013480705321 : Int) * (4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649 : Int) = (5399498371641153270310006140175548835292661148851638019299006802501038757188342752635737645092070926230601 : Int) * 14132283773228866033262174636461783913597883376899460877837798506024056221371598929220078760481 * 344788750331204907154729 := rfl
  have hBridge15 : (q11EdgeS004G039082F02LogP4 * (q11EdgeS004G039082F02LogY ^ 2)) = N3.frac (5399498371641153270310006140175548835292661148851638019299006802501038757188342752635737645092070926230601) (4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5399498371641153270310006140175548835292661148851638019299006802501038757188342752635737645092070926230601 : Int) * 4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649 = (5399498371641153270310006140175548835292661148851638019299006802501038757188342752635737645092070926230601 : Int) * 4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649 := rfl
  have hBridge19 : (q11EdgeS004G039082F02LogP4 * (q11EdgeS004G039082F02LogY ^ 2)) = q11EdgeS004G039082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 4 q11EdgeS004G039082F02LogP4 q11EdgeS004G039082F02LogP5 q11EdgeS004G039082F02LogP4_exact hBridge19
theorem q11EdgeS004G039082F02LogP6_exact : (q11EdgeS004G039082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F02LogP6 := by
  have hBridge1 : q11EdgeS004G039082F02LogP6 = N3.frac (7565264166071067099227014883424307001966131192019799416771509175704547929582863921713751312371354410343278904175146261373727921) (1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121) := rfl
  have hBridge2 : q11EdgeS004G039082F02LogP5 = N3.frac (5399498371641153270310006140175548835292661148851638019299006802501038757188342752635737645092070926230601) (4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649) := rfl
  have hBridge3 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hInt4 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge8 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge10 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge9.trans hBridge8
  have hInt11 : (4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5399498371641153270310006140175548835292661148851638019299006802501038757188342752635737645092070926230601 : Int) * (1401105000013480705321 : Int) * (1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121 : Int) = (7565264166071067099227014883424307001966131192019799416771509175704547929582863921713751312371354410343278904175146261373727921 : Int) * 4872652461497545918522473415397349567887229181649322354153516035062584911935838085907877461598035287867078446797464649 * 344788750331204907154729 := rfl
  have hBridge15 : (q11EdgeS004G039082F02LogP5 * (q11EdgeS004G039082F02LogY ^ 2)) = N3.frac (7565264166071067099227014883424307001966131192019799416771509175704547929582863921713751312371354410343278904175146261373727921) (1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7565264166071067099227014883424307001966131192019799416771509175704547929582863921713751312371354410343278904175146261373727921 : Int) * 1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121 = (7565264166071067099227014883424307001966131192019799416771509175704547929582863921713751312371354410343278904175146261373727921 : Int) * 1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121 := rfl
  have hBridge19 : (q11EdgeS004G039082F02LogP5 * (q11EdgeS004G039082F02LogY ^ 2)) = q11EdgeS004G039082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02LogY ^ 2) 5 q11EdgeS004G039082F02LogP5 q11EdgeS004G039082F02LogP6 q11EdgeS004G039082F02LogP5_exact hBridge19
def q11EdgeS004G039082F02LogPositive : QI := ⟨((1594432356843 : Rat) / 549755813888), ((398608089211 : Rat) / 137438953472)⟩
theorem q11EdgeS004G039082F02LogPositive_exact : logPos q11EdgeS004G039082F02LogArgument q11EdgeS004G039082F02LogK = q11EdgeS004G039082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082F02LogArgument q11EdgeS004G039082F02LogK q11EdgeS004G039082F02LogDown q11EdgeS004G039082F02LogUp q11EdgeS004G039082F02LogY q11EdgeS004G039082F02LogH0 q11EdgeS004G039082F02LogP6 q11EdgeS004G039082F02LogPositive
    q11EdgeS004G039082F02LogDown_exact q11EdgeS004G039082F02LogUp_exact q11EdgeS004G039082F02LogY_exact q11EdgeS004G039082F02LogH0_exact q11EdgeS004G039082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F02LogDown = N3.frac (312309244083) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G039082F02LogUp = N3.frac (1249236976333) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082F02LogY = N3.frac (37431337139) (587187151027) := rfl
  have hBridge7 : q11EdgeS004G039082F02LogH0 = N3.frac (2415238091774727190035525015389891616598264182447430525039844589731822643865444890909309788304664737382974477599392515796) (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255) := rfl
  have hBridge8 : q11EdgeS004G039082F02LogP6 = N3.frac (7565264166071067099227014883424307001966131192019799416771509175704547929582863921713751312371354410343278904175146261373727921) (1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (312309244083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312309244082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (587187151027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587187151026 rfl
  have hInt15 : (0 : Int) * 587187151027 ≤ (37431337139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37431337139 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G039082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37431337139 : Int) * (2415238091774727190035525015389891616598264182447430525039844589731822643865444890909309788304664737382974477599392515796 : Int) * (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 : Int) = (90405591284174836289969858237927196633559354935377978127046204246416990979481797863851450959824625031347014229655264640353458947644 : Int) * 587187151027 * 2411962968441285229668624340621688036104178444916414565305990437355979531408239852524399343491027467494203831164745001255 := rfl
  have hBridge21 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0) = N3.frac (90405591284174836289969858237927196633559354935377978127046204246416990979481797863851450959824625031347014229655264640353458947644) (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (90405591284174836289969858237927196633559354935377978127046204246416990979481797863851450959824625031347014229655264640353458947644 : Int) * (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 : Int) = (180811182568349672579939716475854393267118709870755956254092408492833981958963595727702901919649250062694028459310529280706917895288 : Int) * 1 * 1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) = N3.frac (180811182568349672579939716475854393267118709870755956254092408492833981958963595727702901919649250062694028459310529280706917895288) (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (986495407426401221364429683696755306908129287557546828211530125866777763596754762746581051365795628007251930752711568813312774230616618127626080438499267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37431337139 : Int) * (7565264166071067099227014883424307001966131192019799416771509175704547929582863921713751312371354410343278904175146261373727921 : Int) * (986495407426401221364429683696755306908129287557546828211530125866777763596754762746581051365795628007251930752711568813312774230616618127626080438499267 : Int) = (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019 : Int) * 587187151027 * 1680035752998008391422521875190602078208593211273989221721121102802039164206949251369080829186656445789993464479575686887542657902357550675121 := rfl
  have hBridge31 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) = N3.frac (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019) (986495407426401221364429683696755306908129287557546828211530125866777763596754762746581051365795628007251930752711568813312774230616618127626080438499267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (587187151027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (37431337139 : Int) * (37431337139 : Int) * (344788750331204907154729 : Int) = (1401105000013480705321 : Int) * 587187151027 * 587187151027 := rfl
  have hBridge36 : (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) = N3.frac (1401105000013480705321) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G039082F02LogY ^ 2) = (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogY) := pow_two q11EdgeS004G039082F02LogY
  have hBridge38 : (q11EdgeS004G039082F02LogY ^ 2) = N3.frac (1401105000013480705321) (344788750331204907154729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 344788750331204907154729 - (1401105000013480705321 : Int) * 1) * (344788750331204907154729 : Int) = (343387645331191426449408 : Int) * 1 * 344788750331204907154729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2)) = N3.frac (343387645331191426449408) (344788750331204907154729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (986495407426401221364429683696755306908129287557546828211530125866777763596754762746581051365795628007251930752711568813312774230616618127626080438499267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344788750331204907154729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (982486623362223554362914921333839293130450696176705081996500992883202281614455275313335147713523715444001474331377421325562802136984956634155135358992384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (343387645331191426449408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019 : Int) * 344788750331204907154729 * (982486623362223554362914921333839293130450696176705081996500992883202281614455275313335147713523715444001474331377421325562802136984956634155135358992384 : Int) = (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019 : Int) * 986495407426401221364429683696755306908129287557546828211530125866777763596754762746581051365795628007251930752711568813312774230616618127626080438499267 * (343387645331191426449408 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))) = N3.frac (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019) (982486623362223554362914921333839293130450696176705081996500992883202281614455275313335147713523715444001474331377421325562802136984956634155135358992384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (982486623362223554362914921333839293130450696176705081996500992883202281614455275313335147713523715444001474331377421325562802136984956634155135358992384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019 : Int) * (491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192 : Int) = (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019 : Int) * 1 * 982486623362223554362914921333839293130450696176705081996500992883202281614455275313335147713523715444001474331377421325562802136984956634155135358992384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2)))) = N3.frac (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019) (491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G039082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G039082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G039082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G039082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1249236976333 : Int) * 274877906944 - (312309244083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G039082F02LogUp - q11EdgeS004G039082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1249236976332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (312309244083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1249236976332 : Int) = (1 : Int) * 1099511627776 * (312309244083 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G039082F02LogUp - q11EdgeS004G039082F02LogDown) / q11EdgeS004G039082F02LogDown) = N3.frac (1) (1249236976332) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((180811182568349672579939716475854393267118709870755956254092408492833981958963595727702901919649250062694028459310529280706917895288 : Int) * 491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192 - (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019 : Int) * 1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885) * (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) = (10348054371948913121731437600481985734131735808113626923052409477171281221164129564538454657101449784348356260682626869170192757482422951880071438616858449 : Int) * 1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 * 491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) = N3.frac (10348054371948913121731437600481985734131735808113626923052409477171281221164129564538454657101449784348356260682626869170192757482422951880071438616858449) (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G039082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((10348054371948913121731437600481985734131735808113626923052409477171281221164129564538454657101449784348356260682626869170192757482422951880071438616858449 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680) * (7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 : Int) = (22419036792374262154977186402880128642395479064224864349145893458381967250538849740193178920884853161732023572370543088092736547681338419723837003493463397647449224914049 : Int) * 81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) + ((q11EdgeS004G039082F02LogK : Rat) * L2.lo)) = N3.frac (22419036792374262154977186402880128642395479064224864349145893458381967250538849740193178920884853161732023572370543088092736547681338419723837003493463397647449224914049) (7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((180811182568349672579939716475854393267118709870755956254092408492833981958963595727702901919649250062694028459310529280706917895288 : Int) * 491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192 + (283177953545801797624657160398026018178032592507997058332329930885628921407800611090827128025775868499613821384886374414115423088208558019 : Int) * 1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885) * (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) = (10348054371949006570456107715075201870994667156699625673807937116200530890041321822082519231303109757300604766719231741731249769985979609969690547441004719 : Int) * 1416273663821664184935414901859955423927583257240892719749671161407563335670530824276484684508925594974924398257255132369862989538885 * 491243311681111777181457460666919646565225348088352540998250496441601140807227637656667573856761857722000737165688710662781401068492478317077567679496192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) = N3.frac (10348054371949006570456107715075201870994667156699625673807937116200530890041321822082519231303109757300604766719231741731249769985979609969690547441004719) (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1249236976332 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10348054371949006570456107715075201870994667156699625673807937116200530890041321822082519231303109757300604766719231741731249769985979609969690547441004719 : Int) * 1249236976332 + (1 : Int) * 81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680) * (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) = (10348054372013890293851309272948184301668582443289351390737716203402337086787986588522557632596202286173252374724721258857515265327384543474440426857590959 : Int) * 81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 * 1249236976332 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) + ((q11EdgeS004G039082F02LogUp - q11EdgeS004G039082F02LogDown) / q11EdgeS004G039082F02LogDown)) = N3.frac (10348054372013890293851309272948184301668582443289351390737716203402337086787986588522557632596202286173252374724721258857515265327384543474440426857590959) (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G039082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((10348054372013890293851309272948184301668582443289351390737716203402337086787986588522557632596202286173252374724721258857515265327384543474440426857590959 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680) * (7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 : Int) = (22419036792380458861028449473766333585144179068727722647868957447636858507127089634262427094448574126419208546353121100157083146723688820708773213453059797497271383219071 : Int) * 81055146427383443234940481010041741683262182434578169264711331912864188233192560213350149686365706524130121632338637259358931176301258922317798667116871680 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) + ((q11EdgeS004G039082F02LogUp - q11EdgeS004G039082F02LogDown) / q11EdgeS004G039082F02LogDown)) + ((q11EdgeS004G039082F02LogK : Rat) * L2.hi)) = N3.frac (22419036792380458861028449473766333585144179068727722647868957447636858507127089634262427094448574126419208546353121100157083146723688820708773213453059797497271383219071) (7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3188864713686 : Int) * 7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 ≤ (22419036792374262154977186402880128642395479064224864349145893458381967250538849740193178920884853161732023572370543088092736547681338419723837003493463397647449224914049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6583964099033948461789031324133428463043069800814301848750387156518706482935344614502009118295660486628020676003034184480536409625490330527088143574466259555549681025024 rfl
  have hInt114 : (22419036792374262154977186402880128642395479064224864349145893458381967250538849740193178920884853161732023572370543088092736547681338419723837003493463397647449224914049 : Int) * 1099511627776 < ((3188864713686 : Int)+1) * 7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1146057037000391751504090110082283291113251003264579344859931209805164007443279368246990447435932313906239275811487343702345057840984099778182877993533740444450318974975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) + ((q11EdgeS004G039082F02LogK : Rat) * L2.lo))) = N3.frac (3188864713686) 1099511627776 := root129_rdn_cert (3188864713686 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3188864713688 : Int)-1) * 7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 < (22419036792380458861028449473766333585144179068727722647868957447636858507127089634262427094448574126419208546353121100157083146723688820708773213453059797497271383219071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5667293320273256619383581354677746367723006670401569714993727691400566099417588411314818295227833076886320233964407823201947090072541768421757912873789481623846016516095 rfl
  have hInt118 : (22419036792380458861028449473766333585144179068727722647868957447636858507127089634262427094448574126419208546353121100157083146723688820708773213453059797497271383219071 : Int) * 1099511627776 ≤ (3188864713688 : Int) * 7730021136034340213293121434215711754156320804078881193610318366323870490378623982748999565731592800534259951814521528182881467466474430305271021568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2062727815761083593909540079537965386433314133677311478616590674923304390961035571434181270503759723647939717850113704980934377393932661883513108694210518376153983483904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) + ((q11EdgeS004G039082F02LogUp - q11EdgeS004G039082F02LogDown) / q11EdgeS004G039082F02LogDown)) + ((q11EdgeS004G039082F02LogK : Rat) * L2.hi))) = N3.frac (3188864713688) 1099511627776 := root129_rup_cert (3188864713688 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G039082F02LogPositive.lo = N3.frac (1594432356843) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G039082F02LogPositive.hi = N3.frac (398608089211) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3188864713686 : Int) * 549755813888 = (1594432356843 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) + ((q11EdgeS004G039082F02LogK : Rat) * L2.lo))) = q11EdgeS004G039082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3188864713688 : Int) * 137438953472 = (398608089211 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082F02LogY * q11EdgeS004G039082F02LogP6) / ((1 : Rat) - (q11EdgeS004G039082F02LogY ^ 2))))) + ((q11EdgeS004G039082F02LogUp - q11EdgeS004G039082F02LogDown) / q11EdgeS004G039082F02LogDown)) + ((q11EdgeS004G039082F02LogK : Rat) * L2.hi))) = q11EdgeS004G039082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G039082F02LogValue : QI := ⟨((1594432356843 : Rat) / 549755813888), ((398608089211 : Rat) / 137438953472)⟩
theorem q11EdgeS004G039082F02LogValue_exact : logI q11EdgeS004G039082F02LogArgument = q11EdgeS004G039082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082F02LogArgument q11EdgeS004G039082F02LogK q11EdgeS004G039082F02LogPositive q11EdgeS004G039082F02LogValue q11EdgeS004G039082F02LogK_exact q11EdgeS004G039082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F02LogArgument = N3.frac (935501307424644121334540591316449900154553721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (935501307424644121334540591316449900154553721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 935501307424644121334540591316449900154553720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F02LogPositive.lo = N3.frac (1594432356843) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G039082F02LogPositive.hi = N3.frac (398608089211) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G039082F02LogValue.lo = N3.frac (1594432356843) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G039082F02LogValue.hi = N3.frac (398608089211) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1594432356843 : Int) * 549755813888 = (1594432356843 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G039082F02LogPositive.lo = q11EdgeS004G039082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398608089211 : Int) * 137438953472 = (398608089211 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G039082F02LogPositive.hi = q11EdgeS004G039082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082F02AtanMagnitude : Rat := ((29639624229782168275061 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082F02AtanReduced : Rat := ((7549435935350000000000 : Rat) / 29639624229782168275061)
def q11EdgeS004G039082F02AtanRatio : Rat := ((558119511617831724939 : Rat) / 126107932854478673100244)
def q11EdgeS004G039082F02AtanDown : Rat := ((38016721 : Rat) / 8589934592)
def q11EdgeS004G039082F02AtanUp : Rat := ((4866140289 : Rat) / 1099511627776)
def q11EdgeS004G039082F02AtanIndex : Nat := 1
theorem q11EdgeS004G039082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082F02AtanArgument = q11EdgeS004G039082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082F02AtanArgument = N3.frac (29639624229782168275061) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (29639624229782168275061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29639624229782168275061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082F02AtanMagnitude = N3.frac (29639624229782168275061) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29639624229782168275061 : Int) * 7549435935350000000000 = (29639624229782168275061 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082F02AtanArgument = q11EdgeS004G039082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082F02AtanMagnitude = q11EdgeS004G039082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G039082F02AtanMagnitude = N3.frac (29639624229782168275061) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (1 : Int) * 7549435935350000000000 < (29639624229782168275061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22090188294432168275060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7549435935350000000000 * (29639624229782168275061 : Int) = (7549435935350000000000 : Int) * 1 * (29639624229782168275061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082F02AtanMagnitude) = N3.frac (7549435935350000000000) (29639624229782168275061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082F02AtanReduced = N3.frac (7549435935350000000000) (29639624229782168275061) := rfl
  have hInt14 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7549435935350000000000 : Int) * 29639624229782168275061 = (7549435935350000000000 : Int) * 29639624229782168275061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082F02AtanMagnitude) = q11EdgeS004G039082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082F02AtanIndex_exact : atIdx q11EdgeS004G039082F02AtanReduced = q11EdgeS004G039082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G039082F02AtanReduced = N3.frac (7549435935350000000000) (29639624229782168275061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29639624229782168275061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29639624229782168275060 rfl
  have hInt12 : (1 : Int) * 29639624229782168275061 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30755863253017831724939 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (29639624229782168275061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29639624229782168275060 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (7549435935350000000000 : Int) * 8 < (3 : Int) * 29639624229782168275061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28523385206546504825182 rfl
  have hBridge25 : q11EdgeS004G039082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G039082F02AtanIndex]
theorem q11EdgeS004G039082F02AtanRatio_exact : (q11EdgeS004G039082F02AtanReduced - (q11EdgeS004G039082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082F02AtanReduced * ((q11EdgeS004G039082F02AtanIndex : Rat) / 4)) = q11EdgeS004G039082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G039082F02AtanReduced = N3.frac (7549435935350000000000) (29639624229782168275061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G039082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G039082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118558496919128673100244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7549435935350000000000 : Int) * 4 - (1 : Int) * 29639624229782168275061) * (118558496919128673100244 : Int) = (558119511617831724939 : Int) * 29639624229782168275061 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082F02AtanReduced - ((q11EdgeS004G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (558119511617831724939) (118558496919128673100244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7549435935350000000000 : Int) * (1 : Int) * (29639624229782168275061 : Int) = (1887358983837500000000 : Int) * 29639624229782168275061 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082F02AtanReduced * ((q11EdgeS004G039082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1887358983837500000000) (29639624229782168275061) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 29639624229782168275061 + (1887358983837500000000 : Int) * 1) * (29639624229782168275061 : Int) = (31526983213619668275061 : Int) * 1 * 29639624229782168275061 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082F02AtanReduced * ((q11EdgeS004G039082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (31526983213619668275061) (29639624229782168275061) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (118558496919128673100244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29639624229782168275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126107932854478673100244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31526983213619668275061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (558119511617831724939 : Int) * 29639624229782168275061 * (126107932854478673100244 : Int) = (558119511617831724939 : Int) * 118558496919128673100244 * (31526983213619668275061 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082F02AtanReduced - ((q11EdgeS004G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F02AtanReduced * ((q11EdgeS004G039082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (558119511617831724939) (126107932854478673100244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082F02AtanRatio = N3.frac (558119511617831724939) (126107932854478673100244) := rfl
  have hInt35 : (126107932854478673100244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (126107932854478673100244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (558119511617831724939 : Int) * 126107932854478673100244 = (558119511617831724939 : Int) * 126107932854478673100244 := rfl
  have hBridge38 : ((q11EdgeS004G039082F02AtanReduced - ((q11EdgeS004G039082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082F02AtanReduced * ((q11EdgeS004G039082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082F02AtanDown_exact : rdn q11EdgeS004G039082F02AtanRatio = q11EdgeS004G039082F02AtanDown := by
  have hBridge1 : q11EdgeS004G039082F02AtanRatio = N3.frac (558119511617831724939) (126107932854478673100244) := rfl
  have hInt2 : 0 < (126107932854478673100244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4866140288 : Int) * 126107932854478673100244 ≤ (558119511617831724939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12890790705454593275392 rfl
  have hInt4 : (558119511617831724939 : Int) * 1099511627776 < ((4866140288 : Int)+1) * 126107932854478673100244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113217142149024079824851 rfl
  have hBridge5 : (rdn q11EdgeS004G039082F02AtanRatio) = N3.frac (4866140288) 1099511627776 := root129_rdn_cert (4866140288 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4866140288 : Int) * 8589934592 = (38016721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082F02AtanRatio) = q11EdgeS004G039082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082F02AtanUp_exact : rup q11EdgeS004G039082F02AtanRatio = q11EdgeS004G039082F02AtanUp := by
  have hBridge1 : q11EdgeS004G039082F02AtanRatio = N3.frac (558119511617831724939) (126107932854478673100244) := rfl
  have hInt2 : 0 < (126107932854478673100244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4866140289 : Int)-1) * 126107932854478673100244 < (558119511617831724939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12890790705454593275391 rfl
  have hInt4 : (558119511617831724939 : Int) * 1099511627776 ≤ (4866140289 : Int) * 126107932854478673100244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113217142149024079824852 rfl
  have hBridge5 : (rup q11EdgeS004G039082F02AtanRatio) = N3.frac (4866140289) 1099511627776 := root129_rup_cert (4866140289 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082F02AtanUp = N3.frac (4866140289) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4866140289 : Int) * 1099511627776 = (4866140289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082F02AtanRatio) = q11EdgeS004G039082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082F02AtanH0 : Rat := ((7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437 : Rat) / (3465 * 2 ^ 330))
def q11EdgeS004G039082F02AtanH1 : Rat := ((34237002584937627807523511743485015178340002949903360172417703644928892963953878203 : Rat) / (3465 * 2 ^ 264))
def q11EdgeS004G039082F02AtanH2 : Rat := ((278398121169129393616519430016283442803869041777728867617461797 : Rat) / (3465 * 2 ^ 198))
def q11EdgeS004G039082F02AtanH3 : Rat := ((538999057886301698580669153020954777173759 : Rat) / (693 * 2 ^ 132))
def q11EdgeS004G039082F02AtanH4 : Rat := ((811643731803539944535 : Rat) / (99 * 2 ^ 66))
def q11EdgeS004G039082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082F02AtanP1 : Rat := ((1445271075591841 : Rat) / (1 * 2 ^ 66))
def q11EdgeS004G039082F02AtanP2 : Rat := ((2088808481942396981948425769281 : Rat) / (1 * 2 ^ 132))
def q11EdgeS004G039082F02AtanP3 : Rat := ((3018894481402248674938627078319791102792036321 : Rat) / (1 * 2 ^ 198))
def q11EdgeS004G039082F02AtanP4 : Rat := ((4363120874234500978613463374531705669567545321158256643256961 : Rat) / (1 * 2 ^ 264))
def q11EdgeS004G039082F02AtanP5 : Rat := ((6305892398842110852777053514466136651685700226604139414345503295704918055201 : Rat) / (1 * 2 ^ 330))
def q11EdgeS004G039082F02AtanP6 : Rat := ((9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS004G039082F02AtanH6_exact : hsum (-q11EdgeS004G039082F02AtanDown ^ 2) 6 0 = q11EdgeS004G039082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge8 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (-1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082F02AtanH5_exact : hsum (-q11EdgeS004G039082F02AtanDown ^ 2) 5 1 = q11EdgeS004G039082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge8 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (-1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1445271075591841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH6)) = q11EdgeS004G039082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F02AtanDown ^ 2) 5 0 q11EdgeS004G039082F02AtanH6 q11EdgeS004G039082F02AtanH5 q11EdgeS004G039082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_29672ceb6471c578 : q11EdgeS004G039082F02AtanH4 = N3.frac (811643731803539944535) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanH4_exact : hsum (-q11EdgeS004G039082F02AtanDown ^ 2) 4 2 = q11EdgeS004G039082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge8 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (-1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F02AtanH4 = N3.frac (811643731803539944535) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_29672ceb6471c578
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1445271075591841 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-1445271075591841 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH5) = N3.frac (-1445271075591841) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-1445271075591841 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (811643731803539944535 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH5)) = N3.frac (811643731803539944535) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (811643731803539944535 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (811643731803539944535 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH5)) = q11EdgeS004G039082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F02AtanDown ^ 2) 4 1 q11EdgeS004G039082F02AtanH5 q11EdgeS004G039082F02AtanH4 q11EdgeS004G039082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c165cf2b07572064 : q11EdgeS004G039082F02AtanH3 = N3.frac (538999057886301698580669153020954777173759) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanH3_exact : hsum (-q11EdgeS004G039082F02AtanDown ^ 2) 3 3 = q11EdgeS004G039082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge8 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (-1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F02AtanH3 = N3.frac (538999057886301698580669153020954777173759) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_c165cf2b07572064
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F02AtanH4 = N3.frac (811643731803539944535) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_29672ceb6471c578
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1445271075591841 : Int) * (811643731803539944535 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-1173045209261077902317878709438538935 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH4) = N3.frac (-1173045209261077902317878709438538935) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-1173045209261077902317878709438538935 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (538999057886301698580669153020954777173759 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH4)) = N3.frac (538999057886301698580669153020954777173759) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (538999057886301698580669153020954777173759 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (538999057886301698580669153020954777173759 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH4)) = q11EdgeS004G039082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F02AtanDown ^ 2) 3 2 q11EdgeS004G039082F02AtanH4 q11EdgeS004G039082F02AtanH3 q11EdgeS004G039082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0ce82e904467219f : q11EdgeS004G039082F02AtanH2 = N3.frac (278398121169129393616519430016283442803869041777728867617461797) (((3465 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanH2_exact : hsum (-q11EdgeS004G039082F02AtanDown ^ 2) 2 4 = q11EdgeS004G039082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge8 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (-1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F02AtanH2 = N3.frac (278398121169129393616519430016283442803869041777728867617461797) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_0ce82e904467219f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F02AtanH3 = N3.frac (538999057886301698580669153020954777173759) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_c165cf2b07572064
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1445271075591841 : Int) * (538999057886301698580669153020954777173759 : Int) * (((693 * 2 ^ 198 : Nat) : Int) : Int) = (-778999748134324225100496364595616620525379027998219700319 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH3) = N3.frac (-778999748134324225100496364595616620525379027998219700319) (((693 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 198 : Nat) : Int) + (-778999748134324225100496364595616620525379027998219700319 : Int) * 5) * (((3465 * 2 ^ 198 : Nat) : Int) : Int) = (278398121169129393616519430016283442803869041777728867617461797 : Int) * 5 * ((693 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH3)) = N3.frac (278398121169129393616519430016283442803869041777728867617461797) (((3465 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (278398121169129393616519430016283442803869041777728867617461797 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) = (278398121169129393616519430016283442803869041777728867617461797 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH3)) = q11EdgeS004G039082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F02AtanDown ^ 2) 2 3 q11EdgeS004G039082F02AtanH3 q11EdgeS004G039082F02AtanH2 q11EdgeS004G039082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_15ec476f226561e7 : q11EdgeS004G039082F02AtanH1 = N3.frac (34237002584937627807523511743485015178340002949903360172417703644928892963953878203) (((3465 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanH1_exact : hsum (-q11EdgeS004G039082F02AtanDown ^ 2) 1 5 = q11EdgeS004G039082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge8 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (-1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F02AtanH1 = N3.frac (34237002584937627807523511743485015178340002949903360172417703644928892963953878203) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_15ec476f226561e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F02AtanH2 = N3.frac (278398121169129393616519430016283442803869041777728867617461797) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_0ce82e904467219f
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1445271075591841 : Int) * (278398121169129393616519430016283442803869041777728867617461797 : Int) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (-402360752024855317957103883825415714866116033241802769114794530861207982398277 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH2) = N3.frac (-402360752024855317957103883825415714866116033241802769114794530861207982398277) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) + (-402360752024855317957103883825415714866116033241802769114794530861207982398277 : Int) * 3) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (34237002584937627807523511743485015178340002949903360172417703644928892963953878203 : Int) * 3 * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH2)) = N3.frac (34237002584937627807523511743485015178340002949903360172417703644928892963953878203) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (34237002584937627807523511743485015178340002949903360172417703644928892963953878203 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) = (34237002584937627807523511743485015178340002949903360172417703644928892963953878203 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH2)) = q11EdgeS004G039082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F02AtanDown ^ 2) 1 4 q11EdgeS004G039082F02AtanH2 q11EdgeS004G039082F02AtanH1 q11EdgeS004G039082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34222947e669b384 : q11EdgeS004G039082F02AtanH0 = N3.frac (7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437) (((3465 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanH0_exact : hsum (-q11EdgeS004G039082F02AtanDown ^ 2) 0 6 = q11EdgeS004G039082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt2 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge8 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (-1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082F02AtanH0 = N3.frac (7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_34222947e669b384
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082F02AtanH1 = N3.frac (34237002584937627807523511743485015178340002949903360172417703644928892963953878203) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_15ec476f226561e7
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1445271075591841 : Int) * (34237002584937627807523511743485015178340002949903360172417703644928892963953878203 : Int) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (-49481749550973445996201469484514234846966687647073926188376074483741665575491918741548305454541723 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH1) = N3.frac (-49481749550973445996201469484514234846966687647073926188376074483741665575491918741548305454541723) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) + (-49481749550973445996201469484514234846966687647073926188376074483741665575491918741548305454541723 : Int) * 1) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437 : Int) * 1 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH1)) = N3.frac (7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) = (7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082F02AtanDown ^ 2)) * q11EdgeS004G039082F02AtanH1)) = q11EdgeS004G039082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082F02AtanDown ^ 2) 0 5 q11EdgeS004G039082F02AtanH1 q11EdgeS004G039082F02AtanH0 q11EdgeS004G039082F02AtanH1_exact hBridge33
theorem q11EdgeS004G039082F02AtanP0_exact : (q11EdgeS004G039082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e880850e6c549021 : q11EdgeS004G039082F02AtanP1 = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanP1_exact : (q11EdgeS004G039082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G039082F02AtanP1 = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_e880850e6c549021
  have hBridge2 : q11EdgeS004G039082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge10 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1445271075591841 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F02AtanP0 * (q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1445271075591841 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (1445271075591841 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F02AtanP0 * (q11EdgeS004G039082F02AtanDown ^ 2)) = q11EdgeS004G039082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02AtanDown ^ 2) 0 q11EdgeS004G039082F02AtanP0 q11EdgeS004G039082F02AtanP1 q11EdgeS004G039082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7d455aa489ff866b : q11EdgeS004G039082F02AtanP2 = N3.frac (2088808481942396981948425769281) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanP2_exact : (q11EdgeS004G039082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G039082F02AtanP2 = N3.frac (2088808481942396981948425769281) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_7d455aa489ff866b
  have hBridge2 : q11EdgeS004G039082F02AtanP1 = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_e880850e6c549021
  have hBridge3 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge10 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1445271075591841 : Int) * (1445271075591841 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (2088808481942396981948425769281 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F02AtanP1 * (q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (2088808481942396981948425769281) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2088808481942396981948425769281 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (2088808481942396981948425769281 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F02AtanP1 * (q11EdgeS004G039082F02AtanDown ^ 2)) = q11EdgeS004G039082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02AtanDown ^ 2) 1 q11EdgeS004G039082F02AtanP1 q11EdgeS004G039082F02AtanP2 q11EdgeS004G039082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2e94daee9637a531 : q11EdgeS004G039082F02AtanP3 = N3.frac (3018894481402248674938627078319791102792036321) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanP3_exact : (q11EdgeS004G039082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G039082F02AtanP3 = N3.frac (3018894481402248674938627078319791102792036321) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_2e94daee9637a531
  have hBridge2 : q11EdgeS004G039082F02AtanP2 = N3.frac (2088808481942396981948425769281) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_7d455aa489ff866b
  have hBridge3 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge10 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2088808481942396981948425769281 : Int) * (1445271075591841 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (3018894481402248674938627078319791102792036321 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F02AtanP2 * (q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (3018894481402248674938627078319791102792036321) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3018894481402248674938627078319791102792036321 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (3018894481402248674938627078319791102792036321 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F02AtanP2 * (q11EdgeS004G039082F02AtanDown ^ 2)) = q11EdgeS004G039082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02AtanDown ^ 2) 2 q11EdgeS004G039082F02AtanP2 q11EdgeS004G039082F02AtanP3 q11EdgeS004G039082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e490edd01468c57b : q11EdgeS004G039082F02AtanP4 = N3.frac (4363120874234500978613463374531705669567545321158256643256961) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanP4_exact : (q11EdgeS004G039082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G039082F02AtanP4 = N3.frac (4363120874234500978613463374531705669567545321158256643256961) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_e490edd01468c57b
  have hBridge2 : q11EdgeS004G039082F02AtanP3 = N3.frac (3018894481402248674938627078319791102792036321) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_2e94daee9637a531
  have hBridge3 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge10 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3018894481402248674938627078319791102792036321 : Int) * (1445271075591841 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (4363120874234500978613463374531705669567545321158256643256961 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F02AtanP3 * (q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (4363120874234500978613463374531705669567545321158256643256961) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4363120874234500978613463374531705669567545321158256643256961 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (4363120874234500978613463374531705669567545321158256643256961 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F02AtanP3 * (q11EdgeS004G039082F02AtanDown ^ 2)) = q11EdgeS004G039082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02AtanDown ^ 2) 3 q11EdgeS004G039082F02AtanP3 q11EdgeS004G039082F02AtanP4 q11EdgeS004G039082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_203f1e3e67523a42 : q11EdgeS004G039082F02AtanP5 = N3.frac (6305892398842110852777053514466136651685700226604139414345503295704918055201) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanP5_exact : (q11EdgeS004G039082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G039082F02AtanP5 = N3.frac (6305892398842110852777053514466136651685700226604139414345503295704918055201) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_203f1e3e67523a42
  have hBridge2 : q11EdgeS004G039082F02AtanP4 = N3.frac (4363120874234500978613463374531705669567545321158256643256961) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_e490edd01468c57b
  have hBridge3 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge10 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4363120874234500978613463374531705669567545321158256643256961 : Int) * (1445271075591841 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (6305892398842110852777053514466136651685700226604139414345503295704918055201 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F02AtanP4 * (q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (6305892398842110852777053514466136651685700226604139414345503295704918055201) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6305892398842110852777053514466136651685700226604139414345503295704918055201 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (6305892398842110852777053514466136651685700226604139414345503295704918055201 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F02AtanP4 * (q11EdgeS004G039082F02AtanDown ^ 2)) = q11EdgeS004G039082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02AtanDown ^ 2) 4 q11EdgeS004G039082F02AtanP4 q11EdgeS004G039082F02AtanP5 q11EdgeS004G039082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_53a057f5b336f7ab : q11EdgeS004G039082F02AtanP6 = N3.frac (9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanP6_exact : (q11EdgeS004G039082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G039082F02AtanP6 = N3.frac (9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_53a057f5b336f7ab
  have hBridge2 : q11EdgeS004G039082F02AtanP5 = N3.frac (6305892398842110852777053514466136651685700226604139414345503295704918055201) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_203f1e3e67523a42
  have hBridge3 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hInt4 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (38016721 : Int) * (38016721 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (1445271075591841 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082F02AtanDown ^ 2) = (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanDown) := pow_two q11EdgeS004G039082F02AtanDown
  have hBridge10 : (q11EdgeS004G039082F02AtanDown ^ 2) = N3.frac (1445271075591841) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6305892398842110852777053514466136651685700226604139414345503295704918055201 : Int) * (1445271075591841 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082F02AtanP5 * (q11EdgeS004G039082F02AtanDown ^ 2)) = N3.frac (9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082F02AtanP5 * (q11EdgeS004G039082F02AtanDown ^ 2)) = q11EdgeS004G039082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082F02AtanDown ^ 2) 5 q11EdgeS004G039082F02AtanP5 q11EdgeS004G039082F02AtanP6 q11EdgeS004G039082F02AtanP5_exact hBridge19
def q11EdgeS004G039082F02AtanSeries : QI := ⟨((276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599 : Rat) / (45045 * 2 ^ 429)), ((276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS004G039082F02AtanShifted : QI := ⟨((1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663 : Rat) / (4295825958251953125 * 2 ^ 429)), ((1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521 : Rat) / (4295825958251953125 * 2 ^ 429))⟩
def q11EdgeS004G039082F02AtanPositive : QI := ⟨((7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399 : Rat) / (4295825958251953125 * 2 ^ 429)), ((7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777 : Rat) / (4295825958251953125 * 2 ^ 429))⟩
def q11EdgeS004G039082F02AtanValue : QI := ⟨((1452885828995 : Rat) / 1099511627776), ((1452885828997 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0398530f4a29c6f8 : q11EdgeS004G039082F02AtanSeries.lo = N3.frac (276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af1fc0553be4a609 : q11EdgeS004G039082F02AtanSeries.hi = N3.frac (276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanSeries_exact : atser q11EdgeS004G039082F02AtanRatio = q11EdgeS004G039082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082F02AtanRatio q11EdgeS004G039082F02AtanDown q11EdgeS004G039082F02AtanUp q11EdgeS004G039082F02AtanH0 q11EdgeS004G039082F02AtanP6 q11EdgeS004G039082F02AtanSeries
    q11EdgeS004G039082F02AtanDown_exact q11EdgeS004G039082F02AtanUp_exact q11EdgeS004G039082F02AtanH0_exact q11EdgeS004G039082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F02AtanDown = N3.frac (38016721) (8589934592) := rfl
  have hBridge5 : q11EdgeS004G039082F02AtanUp = N3.frac (4866140289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082F02AtanH0 = N3.frac (7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_34222947e669b384
  have hBridge7 : q11EdgeS004G039082F02AtanP6 = N3.frac (9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_53a057f5b336f7ab
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt10 : (0 : Int) * 8589934592 ≤ (38016721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38016721 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (38016721 : Int) * (7578774279623585344504724015493073516713885111357334018289106775136003400560262082050731610079426958437 : Int) * (((3465 * 2 ^ 363 : Nat) : Int) : Int) = (288120147310425829061724976078999853317400607104525698677105869609555178334150727260201771466270362518778025077 : Int) * 8589934592 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanH0) = N3.frac (288120147310425829061724976078999853317400607104525698677105869609555178334150727260201771466270362518778025077) (((3465 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (38016721 : Int) * (9113723889840951970685372597403425498733845310702224678634616444725146816460553017783215041 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (346473898391118205443945988816531351629650450434124789686966874321127828205419051582772524696700561 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanP6) = N3.frac (346473898391118205443945988816531351629650450434124789686966874321127828205419051582772524696700561) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (346473898391118205443945988816531351629650450434124789686966874321127828205419051582772524696700561 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (346473898391118205443945988816531351629650450434124789686966874321127828205419051582772524696700561 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanP6) / (13 : Rat)) = N3.frac (346473898391118205443945988816531351629650450434124789686966874321127828205419051582772524696700561) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((288120147310425829061724976078999853317400607104525698677105869609555178334150727260201771466270362518778025077 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (346473898391118205443945988816531351629650450434124789686966874321127828205419051582772524696700561 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanH0) - ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanP6) / (13 : Rat))) = N3.frac (276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((288120147310425829061724976078999853317400607104525698677105869609555178334150727260201771466270362518778025077 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (346473898391118205443945988816531351629650450434124789686966874321127828205419051582772524696700561 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (276373688235575874812791366824813222370627550357634328483650445567415740599252143981269772660440594853948581960249101424377108914329 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanH0) + ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanP6) / (13 : Rat))) = N3.frac (276373688235575874812791366824813222370627550357634328483650445567415740599252143981269772660440594853948581960249101424377108914329) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4866140289 : Int) * 8589934592 - (38016721 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge43 : (q11EdgeS004G039082F02AtanUp - q11EdgeS004G039082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((276373688235575874812791366824813222370627550357634328483650445567415740599252143981269772660440594853948581960249101424377108914329 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanH0) + ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F02AtanUp - q11EdgeS004G039082F02AtanDown)) = N3.frac (276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082F02AtanSeries.lo = N3.frac (276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0398530f4a29c6f8
  have hBridge52 : q11EdgeS004G039082F02AtanSeries.hi = N3.frac (276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_af1fc0553be4a609
  have hInt53 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanH0) - ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanP6) / (13 : Rat))) = q11EdgeS004G039082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanH0) + ((q11EdgeS004G039082F02AtanDown * q11EdgeS004G039082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G039082F02AtanUp - q11EdgeS004G039082F02AtanDown)) = q11EdgeS004G039082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_738160cb158f6b1e : q11EdgeS004G039082F02AtanShifted.lo = N3.frac (1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35df27b7ed942aa7 : q11EdgeS004G039082F02AtanShifted.hi = N3.frac (1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanShifted_exact : atanS q11EdgeS004G039082F02AtanReduced = q11EdgeS004G039082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082F02AtanReduced q11EdgeS004G039082F02AtanRatio q11EdgeS004G039082F02AtanIndex q11EdgeS004G039082F02AtanSeries q11EdgeS004G039082F02AtanShifted
    q11EdgeS004G039082F02AtanIndex_exact q11EdgeS004G039082F02AtanRatio_exact q11EdgeS004G039082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082F02AtanSeries.lo = N3.frac (276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0398530f4a29c6f8
  have hBridge9 : q11EdgeS004G039082F02AtanSeries.hi = N3.frac (276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_af1fc0553be4a609
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (276373688235575874812791366822412158254777101193907782781151883300622262977743659188739092221395179004485027932780487828228974026599 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G039082F02AtanSeries.lo) = N3.frac (1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (276373688292371502624522224940560721932578561040828467857670159012463128643868097171576711924157574804389894761533407274724965769369 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G039082F02AtanSeries.hi) = N3.frac (1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082F02AtanShifted.lo = N3.frac (1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_738160cb158f6b1e
  have hBridge21 : q11EdgeS004G039082F02AtanShifted.hi = N3.frac (1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_35df27b7ed942aa7
  have hInt22 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G039082F02AtanSeries.lo) = q11EdgeS004G039082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G039082F02AtanSeries.hi) = q11EdgeS004G039082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0f2f3bcd472ef915 : q11EdgeS004G039082F02AtanPositive.lo = N3.frac (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_54b46ebc24eef338 : q11EdgeS004G039082F02AtanPositive.hi = N3.frac (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS004G039082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082F02AtanPositive_exact : atanP q11EdgeS004G039082F02AtanMagnitude = q11EdgeS004G039082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082F02AtanMagnitude q11EdgeS004G039082F02AtanReduced q11EdgeS004G039082F02AtanShifted q11EdgeS004G039082F02AtanPositive
    q11EdgeS004G039082F02AtanReduced_exact q11EdgeS004G039082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F02AtanMagnitude = N3.frac (29639624229782168275061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (1 : Int) * 7549435935350000000000 < (29639624229782168275061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22090188294432168275060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082F02AtanShifted.lo = N3.frac (1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_738160cb158f6b1e
  have hBridge24 : q11EdgeS004G039082F02AtanShifted.hi = N3.frac (1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_35df27b7ed942aa7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) - (1485316017669288783345182943846529068052802817981523135946241659175509117003830629751624389346843670232307407060008097230508733738144042063781192521 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F02AtanShifted.hi) = N3.frac (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) - (1485316017663872330180450414731822964820656447401646628139672313341526217977467381814267131836385028990304870863135969054592731575160488759773076663 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F02AtanShifted.lo) = N3.frac (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082F02AtanPositive.lo = N3.frac (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0f2f3bcd472ef915
  have hBridge46 : q11EdgeS004G039082F02AtanPositive.hi = N3.frac (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_54b46ebc24eef338
  have hInt47 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082F02AtanShifted.hi) = q11EdgeS004G039082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082F02AtanShifted.lo) = q11EdgeS004G039082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082F02AtanValue_exact : atanI q11EdgeS004G039082F02AtanArgument = q11EdgeS004G039082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082F02AtanArgument q11EdgeS004G039082F02AtanMagnitude q11EdgeS004G039082F02AtanPositive q11EdgeS004G039082F02AtanValue
    q11EdgeS004G039082F02AtanMagnitude_exact q11EdgeS004G039082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F02AtanArgument = N3.frac (29639624229782168275061) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (29639624229782168275061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29639624229782168275061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082F02AtanPositive.lo = N3.frac (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_0f2f3bcd472ef915
  have hBridge10 : q11EdgeS004G039082F02AtanPositive.hi = N3.frac (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_54b46ebc24eef338
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1452885828995 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) ≤ (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3517874414981072329592485842300205832025388149796496737419607187285523081505686621888900417000298750840953145653808885444732034916489825951231770624 rfl
  have hInt13 : (7869488029153024162683451716713253071528772478038569121328024071814765760439892926795909715391706475698778801998126710299622512975237929381288713399 : Int) * 1099511627776 < ((1452885828995 : Int)+1) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2437578807850277298365319167767028465788709639028712767115793809341598691742242292650229179851096250350996083479626549518310269083510174048768229375 rfl
  have hBridge14 : (rdn q11EdgeS004G039082F02AtanPositive.lo) = N3.frac (1452885828995) 1099511627776 := root129_rdn_cert (1452885828995 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1452885828997 : Int)-1) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) < (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3517874460817702800098113001646413187096990738394495109190469781862227607415607125389362252696594544793717777631638454304333261938982408456557821951 rfl
  have hInt17 : (7869488029158440615877961511942115922900707873668781800623663906592874706988933179716402581768404761513476986179255813481498261283888659860112040777 : Int) * 1099511627776 ≤ (1452885828997 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2437578762013646827859692008420821110717107050430714395344931214764894165832321789149767344154800456398231451501796980658709042061017591543442178048 rfl
  have hBridge18 : (rup q11EdgeS004G039082F02AtanPositive.hi) = N3.frac (1452885828997) 1099511627776 := root129_rup_cert (1452885828997 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082F02AtanValue.lo = N3.frac (1452885828995) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082F02AtanValue.hi = N3.frac (1452885828997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1452885828995 : Int) * 1099511627776 = (1452885828995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082F02AtanPositive.lo) = q11EdgeS004G039082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1452885828997 : Int) * 1099511627776 = (1452885828997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082F02AtanPositive.hi) = q11EdgeS004G039082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082F02 : EV := ⟨⟨((1786939780921 : Rat) / 549755813888), ((3573879561849 : Rat) / 1099511627776)⟩, ⟨((1594432356843 : Rat) / 1099511627776), ((398608089211 : Rat) / 274877906944)⟩, ⟨((1452885828995 : Rat) / 1099511627776), ((1452885828997 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G039082F02AtU_exact : edge q11EdgeS004G039082F02U q11EdgeS004G039082Y = q11EdgeS004G039082F02 := by
  refine q11Edge082_exact q11EdgeS004G039082F02U q11EdgeS004G039082Y q11EdgeS004G039082F02LogArgument q11EdgeS004G039082F02AtanArgument q11EdgeS004G039082F02LogValue q11EdgeS004G039082F02AtanValue q11EdgeS004G039082F02
    q11EdgeS004G039082F02LogArgument_exact q11EdgeS004G039082F02AtanArgument_exact q11EdgeS004G039082F02LogValue_exact q11EdgeS004G039082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082F02U = N3.frac (29639624229782168275061) (7173642109874103445000) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (29639624229782168275061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29639624229782168275061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082F02LogValue.lo = N3.frac (1594432356843) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G039082F02LogValue.hi = N3.frac (398608089211) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1594432356843 : Int) * (1099511627776 : Int) = (1594432356843 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.lo) = N3.frac (1594432356843) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (398608089211 : Int) * (274877906944 : Int) = (398608089211 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.hi) = N3.frac (398608089211) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082F02AtanValue.lo = N3.frac (1452885828995) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082F02AtanValue.hi = N3.frac (1452885828997) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1594432356843 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (494920729067 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.lo) - (1 : Rat)) = N3.frac (494920729067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29639624229782168275061 : Int) * (494920729067 : Int) * (7887502913310134521240559288320000 : Int) = (14669264433075709057289267913898087 : Int) * 7173642109874103445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.lo) - (1 : Rat))) = N3.frac (14669264433075709057289267913898087) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (1452885828995 : Int) * (12324223302047085189438373888 : Int) = (17138232011524418711676953125 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082F02AtanValue.lo) = N3.frac (17138232011524418711676953125) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14669264433075709057289267913898087 : Int) * 12324223302047085189438373888 + (17138232011524418711676953125 : Int) * 7887502913310134521240559288320000) * (7887502913310134521240559288320000 : Int) = (25637732920451337032762517913898087 : Int) * 7887502913310134521240559288320000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F02AtanValue.lo)) = N3.frac (25637732920451337032762517913898087) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((398608089211 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (123730182267 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.hi) - (1 : Rat)) = N3.frac (123730182267) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1971875728327533630310139822080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29639624229782168275061 : Int) * (123730182267 : Int) * (1971875728327533630310139822080000 : Int) = (3667316108276337170379762520543287 : Int) * 7173642109874103445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.hi) - (1 : Rat))) = N3.frac (3667316108276337170379762520543287) (1971875728327533630310139822080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (1452885828997 : Int) * (12324223302047085189438373888 : Int) = (17138232011548010698974921875 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082F02AtanValue.hi) = N3.frac (17138232011548010698974921875) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1971875728327533630310139822080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1971875728327533630310139822080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3667316108276337170379762520543287 : Int) * 12324223302047085189438373888 + (17138232011548010698974921875 : Int) * 1971875728327533630310139822080000) * (1971875728327533630310139822080000 : Int) = (6409433230124018882215750020543287 : Int) * 1971875728327533630310139822080000 * 12324223302047085189438373888 := rfl
  have hBridge77 : ((q11EdgeS004G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F02AtanValue.hi)) = N3.frac (6409433230124018882215750020543287) (1971875728327533630310139822080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7887502913310134521240559288320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3573879561842 : Int) * 7887502913310134521240559288320000 ≤ (25637732920451337032762517913898087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3469828859017441930340502457024512 rfl
  have hInt80 : (25637732920451337032762517913898087 : Int) * 1099511627776 < ((3573879561842 : Int)+1) * 7887502913310134521240559288320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4417674054292692590900056831295487 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F02AtanValue.lo))) = N3.frac (3573879561842) 1099511627776 := root129_rdn_cert (3573879561842 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1971875728327533630310139822080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3573879561849 : Int)-1) * 1971875728327533630310139822080000 < (6409433230124018882215750020543287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1333827012712003025367853235699711 rfl
  have hInt84 : (6409433230124018882215750020543287 : Int) * 1099511627776 ≤ (3573879561849 : Int) * 1971875728327533630310139822080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 638048715615530604942286586380288 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F02AtanValue.hi))) = N3.frac (3573879561849) 1099511627776 := root129_rup_cert (3573879561849 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082F02.g.lo = N3.frac (1786939780921) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3573879561842 : Int) * 549755813888 = (1786939780921 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F02AtanValue.lo))) = q11EdgeS004G039082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082F02.g.hi = N3.frac (3573879561849) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3573879561849 : Int) * 1099511627776 = (3573879561849 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082F02AtanValue.hi))) = q11EdgeS004G039082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082F02.l.lo = N3.frac (1594432356843) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1594432356843 : Int) * 1099511627776 = (1594432356843 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.lo) = q11EdgeS004G039082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082F02.l.hi = N3.frac (398608089211) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (398608089211 : Int) * 274877906944 = (398608089211 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082F02LogValue.hi) = q11EdgeS004G039082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082F02.a.lo = N3.frac (1452885828995) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1452885828995 : Int) * 1099511627776 = (1452885828995 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082F02AtanValue.lo = q11EdgeS004G039082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082F02.a.hi = N3.frac (1452885828997) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1452885828997 : Int) * 1099511627776 = (1452885828997 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G039082F02AtanValue.hi = q11EdgeS004G039082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082F02_exact : edge (q11EdgeS004G039082X + frequencyEdge 2) q11EdgeS004G039082Y = q11EdgeS004G039082F02 := by
  rw [q11EdgeS004G039082F02U_exact]
  exact q11EdgeS004G039082F02AtU_exact

end Li2Lean.P0.Q11Data
end
