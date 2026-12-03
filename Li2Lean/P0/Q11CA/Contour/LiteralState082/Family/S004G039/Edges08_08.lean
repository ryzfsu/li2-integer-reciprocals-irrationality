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
def q11EdgeS004G039082P08U : Rat := ((2738466317754280356311 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082P08LogArgument : Rat := ((64493180715428616567856302609090649117528721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082P08AtanArgument : Rat := ((2738466317754280356311 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082P08U_exact : q11EdgeS004G039082X - pinnedEdge 8 = q11EdgeS004G039082P08U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (40 : Int) * 7173642109874103445000) * (7173642109874103445000 : Int) = (2738466317754280356311 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 8) = N3.frac (2738466317754280356311) (7173642109874103445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P08U = N3.frac (2738466317754280356311) (7173642109874103445000) := rfl
  have hInt9 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2738466317754280356311 : Int) * 7173642109874103445000 = (2738466317754280356311 : Int) * 7173642109874103445000 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 8) = q11EdgeS004G039082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P08LogArgument_exact : q11EdgeS004G039082P08U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P08LogArgument := by
  have hBridge1 : q11EdgeS004G039082P08U = N3.frac (2738466317754280356311) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2738466317754280356311 : Int) * (2738466317754280356311 : Int) * (51461141120558978443111987842560868025000000 : Int) = (7499197773474687188233802609090649117528721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082P08U * q11EdgeS004G039082P08U) = N3.frac (7499197773474687188233802609090649117528721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08U ^ 2) = (q11EdgeS004G039082P08U * q11EdgeS004G039082P08U) := pow_two q11EdgeS004G039082P08U
  have hBridge8 : (q11EdgeS004G039082P08U ^ 2) = N3.frac (7499197773474687188233802609090649117528721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7499197773474687188233802609090649117528721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (64493180715428616567856302609090649117528721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P08U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P08LogArgument = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64493180715428616567856302609090649117528721 : Int) * 51461141120558978443111987842560868025000000 = (64493180715428616567856302609090649117528721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082P08U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P08AtanArgument_exact : q11EdgeS004G039082P08U / q11EdgeS004G039082Y = q11EdgeS004G039082P08AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P08U = N3.frac (2738466317754280356311) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2738466317754280356311 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (2738466317754280356311 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P08U / q11EdgeS004G039082Y) = N3.frac (2738466317754280356311) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P08AtanArgument = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2738466317754280356311 : Int) * 7549435935350000000000 = (2738466317754280356311 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P08U / q11EdgeS004G039082Y) = q11EdgeS004G039082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P08LogK : Int := 0
def q11EdgeS004G039082P08LogDown : Rat := ((688976192179 : Rat) / 549755813888)
def q11EdgeS004G039082P08LogUp : Rat := ((1377952384359 : Rat) / 1099511627776)
def q11EdgeS004G039082P08LogY : Rat := ((139220378291 : Rat) / 1238732006067)
theorem q11EdgeS004G039082P08LogK_exact : logRed q11EdgeS004G039082P08LogArgument = q11EdgeS004G039082P08LogK := by
  have hBridge1 : q11EdgeS004G039082P08LogArgument = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19920546196167596596171807774963008276178319 : Int) * 64493180715428616567856302609090649117528721 + (24965233141054877111349933826091533967741264 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P08LogArgument.num = (64493180715428616567856302609090649117528721 : Int) ∧ q11EdgeS004G039082P08LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (-19920546196167596596171807774963008276178319) (24965233141054877111349933826091533967741264) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 64493180715428616567856302609090649117528721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (64493180715428616567856302609090649117528721 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 64493180715428616567856302609090649117528721 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64493180715428616567856302609090649117528721 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (64493180715428616567856302609090649117528721 : Int) * 51461141120558978443111987842560868025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P08LogArgument / pow2z (0 : Int)) = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (64493180715428616567856302609090649117528721 : Int) * 3 ≤ (4 : Int) * 51461141120558978443111987842560868025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12365022335950064068879043542971524747413837 rfl
  have hBridge42 : (q11EdgeS004G039082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt45 : (2 : Int) * 51461141120558978443111987842560868025000000 ≤ (64493180715428616567856302609090649117528721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90557259905167892817344932142150211302586163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G039082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 64493180715428616567856302609090649117528721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G039082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G039082P08LogDown_exact : rdn (q11EdgeS004G039082P08LogArgument / pow2z q11EdgeS004G039082P08LogK) = q11EdgeS004G039082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogArgument = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64493180715428616567856302609090649117528721 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (64493180715428616567856302609090649117528721 : Int) * 51461141120558978443111987842560868025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P08LogArgument / pow2z q11EdgeS004G039082P08LogK) = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51461141120558978443111987842560868025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1377952384358 : Int) * 51461141120558978443111987842560868025000000 ≤ (64493180715428616567856302609090649117528721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14886160604559331312239018559549608191354496 rfl
  have hInt18 : (64493180715428616567856302609090649117528721 : Int) * 1099511627776 < ((1377952384358 : Int)+1) * 51461141120558978443111987842560868025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36574980515999647130872969283011259833645503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P08LogArgument / pow2z q11EdgeS004G039082P08LogK)) = N3.frac (1377952384358) 1099511627776 := root129_rdn_cert (1377952384358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P08LogDown = N3.frac (688976192179) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1377952384358 : Int) * 549755813888 = (688976192179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P08LogArgument / pow2z q11EdgeS004G039082P08LogK)) = q11EdgeS004G039082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P08LogUp_exact : rup (q11EdgeS004G039082P08LogArgument / pow2z q11EdgeS004G039082P08LogK) = q11EdgeS004G039082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G039082P08LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogArgument = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64493180715428616567856302609090649117528721 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (64493180715428616567856302609090649117528721 : Int) * 51461141120558978443111987842560868025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P08LogArgument / pow2z q11EdgeS004G039082P08LogK) = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51461141120558978443111987842560868025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1377952384359 : Int)-1) * 51461141120558978443111987842560868025000000 < (64493180715428616567856302609090649117528721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14886160604559331312239018559549608191354495 rfl
  have hInt18 : (64493180715428616567856302609090649117528721 : Int) * 1099511627776 ≤ (1377952384359 : Int) * 51461141120558978443111987842560868025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36574980515999647130872969283011259833645504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P08LogArgument / pow2z q11EdgeS004G039082P08LogK)) = N3.frac (1377952384359) 1099511627776 := root129_rup_cert (1377952384359 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P08LogUp = N3.frac (1377952384359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1377952384359 : Int) * 1099511627776 = (1377952384359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P08LogArgument / pow2z q11EdgeS004G039082P08LogK)) = q11EdgeS004G039082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P08LogY_exact : logCoordinate q11EdgeS004G039082P08LogDown = q11EdgeS004G039082P08LogY := by
  have hBridge1 : q11EdgeS004G039082P08LogDown = N3.frac (688976192179) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((688976192179 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (139220378291 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P08LogDown - (1 : Rat)) = N3.frac (139220378291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((688976192179 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1238732006067 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P08LogDown + (1 : Rat)) = N3.frac (1238732006067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139220378291 : Int) * 549755813888 * (1238732006067 : Int) = (139220378291 : Int) * 549755813888 * (1238732006067 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P08LogDown - (1 : Rat)) / (q11EdgeS004G039082P08LogDown + (1 : Rat))) = N3.frac (139220378291) (1238732006067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P08LogDown = ((q11EdgeS004G039082P08LogDown - (1 : Rat)) / (q11EdgeS004G039082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P08LogDown = N3.frac (139220378291) (1238732006067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt23 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139220378291 : Int) * 1238732006067 = (139220378291 : Int) * 1238732006067 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P08LogDown = q11EdgeS004G039082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P08LogH0 : Rat := ((3289069011389987743659517586409550888711742936140235063361000538251229939875642016158123393704172914715164353488434353003628 : Rat) / 3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865)
def q11EdgeS004G039082P08LogH1 : Rat := ((716914138257065063864415230293806374936410267866339183457861554998529707123888189284218522825062123 : Rat) / 2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785)
def q11EdgeS004G039082P08LogH2 : Rat := ((280733498310540886505657296906541844501719244742198192706778150295798798688 : Rat) / 1390992803579703345591730224750769086851610723383639047330689069204800155065)
def q11EdgeS004G039082P08LogH3 : Rat := ((26157223845591503713913927033771353270647531613735 : Rat) / 181300983881846796076439293215753603420081337660317)
def q11EdgeS004G039082P08LogH4 : Rat := ((1894829737220657518846612 : Rat) / 16879026811402515372893379)
def q11EdgeS004G039082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P08LogP1 : Rat := ((19382313731489144080681 : Rat) / 1534456982854774124808489)
def q11EdgeS004G039082P08LogP2 : Rat := ((375674085585872628424080698193287260637423761 : Rat) / 2354558232231776572421289522282514330130926463121)
def q11EdgeS004G039082P08LogP3 : Rat := ((7281432987615686980750697187755476626800426490045803774638570461241 : Rat) / 3612968320986242456082416168183815810004183697100361161897893686246234169)
def q11EdgeS004G039082P08LogP4 : Rat := ((141131018580781552562769753256389620013237933619110194862040968098049740851478771087385121 : Rat) / 5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641)
def q11EdgeS004G039082P08LogP5 : Rat := ((2735445679377331821288139949795602385972123909326272241966858066130390245390288406059837305286323088727742947401 : Rat) / 8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449)
def q11EdgeS004G039082P08LogP6 : Rat := ((53019266353137909151988191510607629369995098453910950114638806779964776465644005666480890830304730837320770298767289281037543483260081 : Rat) / 13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561)
theorem q11EdgeS004G039082P08LogH6_exact : hsum (q11EdgeS004G039082P08LogY ^ 2) 6 0 = q11EdgeS004G039082P08LogH6 := by
  have hBridge1 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt2 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge6 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge8 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P08LogH5_exact : hsum (q11EdgeS004G039082P08LogY ^ 2) 5 1 = q11EdgeS004G039082P08LogH5 := by
  have hBridge1 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt2 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge6 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge8 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19382313731489144080681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1534456982854774124808489 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH6)) = q11EdgeS004G039082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 5 0 q11EdgeS004G039082P08LogH6 q11EdgeS004G039082P08LogH5 q11EdgeS004G039082P08LogH6_exact hBridge32
theorem q11EdgeS004G039082P08LogH4_exact : hsum (q11EdgeS004G039082P08LogY ^ 2) 4 2 = q11EdgeS004G039082P08LogH4 := by
  have hBridge1 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt2 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge6 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge8 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogH4 = N3.frac (1894829737220657518846612) (16879026811402515372893379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16879026811402515372893379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19382313731489144080681 : Int) * (1 : Int) * (16879026811402515372893379 : Int) = (19382313731489144080681 : Int) * 1534456982854774124808489 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH5) = N3.frac (19382313731489144080681) (16879026811402515372893379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16879026811402515372893379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16879026811402515372893379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16879026811402515372893379 + (19382313731489144080681 : Int) * 9) * (16879026811402515372893379 : Int) = (1894829737220657518846612 : Int) * 9 * 16879026811402515372893379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH5)) = N3.frac (1894829737220657518846612) (16879026811402515372893379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16879026811402515372893379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16879026811402515372893379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1894829737220657518846612 : Int) * 16879026811402515372893379 = (1894829737220657518846612 : Int) * 16879026811402515372893379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH5)) = q11EdgeS004G039082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 4 1 q11EdgeS004G039082P08LogH5 q11EdgeS004G039082P08LogH4 q11EdgeS004G039082P08LogH5_exact hBridge32
theorem q11EdgeS004G039082P08LogH3_exact : hsum (q11EdgeS004G039082P08LogY ^ 2) 3 3 = q11EdgeS004G039082P08LogH3 := by
  have hBridge1 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt2 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge6 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge8 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogH3 = N3.frac (26157223845591503713913927033771353270647531613735) (181300983881846796076439293215753603420081337660317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P08LogH4 = N3.frac (1894829737220657518846612) (16879026811402515372893379) := rfl
  have hInt19 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16879026811402515372893379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25900140554549542296634184745107657631440191094331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19382313731489144080681 : Int) * (1894829737220657518846612 : Int) * (25900140554549542296634184745107657631440191094331 : Int) = (36726184434565916754248898380527948458191502772 : Int) * 1534456982854774124808489 * 16879026811402515372893379 := rfl
  have hBridge23 : ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH4) = N3.frac (36726184434565916754248898380527948458191502772) (25900140554549542296634184745107657631440191094331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25900140554549542296634184745107657631440191094331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (181300983881846796076439293215753603420081337660317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25900140554549542296634184745107657631440191094331 + (36726184434565916754248898380527948458191502772 : Int) * 7) * (181300983881846796076439293215753603420081337660317 : Int) = (26157223845591503713913927033771353270647531613735 : Int) * 7 * 25900140554549542296634184745107657631440191094331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH4)) = N3.frac (26157223845591503713913927033771353270647531613735) (181300983881846796076439293215753603420081337660317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181300983881846796076439293215753603420081337660317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181300983881846796076439293215753603420081337660317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26157223845591503713913927033771353270647531613735 : Int) * 181300983881846796076439293215753603420081337660317 = (26157223845591503713913927033771353270647531613735 : Int) * 181300983881846796076439293215753603420081337660317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH4)) = q11EdgeS004G039082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 3 2 q11EdgeS004G039082P08LogH4 q11EdgeS004G039082P08LogH3 q11EdgeS004G039082P08LogH4_exact hBridge32
theorem q11EdgeS004G039082P08LogH2_exact : hsum (q11EdgeS004G039082P08LogY ^ 2) 2 4 = q11EdgeS004G039082P08LogH2 := by
  have hBridge1 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt2 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge6 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge8 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogH2 = N3.frac (280733498310540886505657296906541844501719244742198192706778150295798798688) (1390992803579703345591730224750769086851610723383639047330689069204800155065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P08LogH3 = N3.frac (26157223845591503713913927033771353270647531613735) (181300983881846796076439293215753603420081337660317) := rfl
  have hInt19 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181300983881846796076439293215753603420081337660317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278198560715940669118346044950153817370322144676727809466137813840960031013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19382313731489144080681 : Int) * (26157223845591503713913927033771353270647531613735 : Int) * (278198560715940669118346044950153817370322144676727809466137813840960031013 : Int) = (506987518920043477462250391277605426279420013094076648128067290967753535 : Int) * 1534456982854774124808489 * 181300983881846796076439293215753603420081337660317 := rfl
  have hBridge23 : ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH3) = N3.frac (506987518920043477462250391277605426279420013094076648128067290967753535) (278198560715940669118346044950153817370322144676727809466137813840960031013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278198560715940669118346044950153817370322144676727809466137813840960031013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1390992803579703345591730224750769086851610723383639047330689069204800155065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278198560715940669118346044950153817370322144676727809466137813840960031013 + (506987518920043477462250391277605426279420013094076648128067290967753535 : Int) * 5) * (1390992803579703345591730224750769086851610723383639047330689069204800155065 : Int) = (280733498310540886505657296906541844501719244742198192706778150295798798688 : Int) * 5 * 278198560715940669118346044950153817370322144676727809466137813840960031013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH3)) = N3.frac (280733498310540886505657296906541844501719244742198192706778150295798798688) (1390992803579703345591730224750769086851610723383639047330689069204800155065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1390992803579703345591730224750769086851610723383639047330689069204800155065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1390992803579703345591730224750769086851610723383639047330689069204800155065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280733498310540886505657296906541844501719244742198192706778150295798798688 : Int) * 1390992803579703345591730224750769086851610723383639047330689069204800155065 = (280733498310540886505657296906541844501719244742198192706778150295798798688 : Int) * 1390992803579703345591730224750769086851610723383639047330689069204800155065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH3)) = q11EdgeS004G039082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 2 3 q11EdgeS004G039082P08LogH3 q11EdgeS004G039082P08LogH2 q11EdgeS004G039082P08LogH3_exact hBridge32
theorem q11EdgeS004G039082P08LogH1_exact : hsum (q11EdgeS004G039082P08LogY ^ 2) 1 5 = q11EdgeS004G039082P08LogH1 := by
  have hBridge1 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt2 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge6 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge8 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogH1 = N3.frac (716914138257065063864415230293806374936410267866339183457861554998529707123888189284218522825062123) (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P08LogH2 = N3.frac (280733498310540886505657296906541844501719244742198192706778150295798798688) (1390992803579703345591730224750769086851610723383639047330689069204800155065) := rfl
  have hInt19 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1390992803579703345591730224750769086851610723383639047330689069204800155065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19382313731489144080681 : Int) * (280733498310540886505657296906541844501719244742198192706778150295798798688 : Int) * (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 : Int) = (5441264739193381055502984623593682313412729646177309100117358377067699444747583336528785948946528 : Int) * 1534456982854774124808489 * 1390992803579703345591730224750769086851610723383639047330689069204800155065 := rfl
  have hBridge23 : ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH2) = N3.frac (5441264739193381055502984623593682313412729646177309100117358377067699444747583336528785948946528) (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 + (5441264739193381055502984623593682313412729646177309100117358377067699444747583336528785948946528 : Int) * 3) * (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 : Int) = (716914138257065063864415230293806374936410267866339183457861554998529707123888189284218522825062123 : Int) * 3 * 2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH2)) = N3.frac (716914138257065063864415230293806374936410267866339183457861554998529707123888189284218522825062123) (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (716914138257065063864415230293806374936410267866339183457861554998529707123888189284218522825062123 : Int) * 2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 = (716914138257065063864415230293806374936410267866339183457861554998529707123888189284218522825062123 : Int) * 2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH2)) = q11EdgeS004G039082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 1 4 q11EdgeS004G039082P08LogH2 q11EdgeS004G039082P08LogH1 q11EdgeS004G039082P08LogH2_exact hBridge32
theorem q11EdgeS004G039082P08LogH0_exact : hsum (q11EdgeS004G039082P08LogY ^ 2) 0 6 = q11EdgeS004G039082P08LogH0 := by
  have hBridge1 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt2 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge6 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge8 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P08LogH0 = N3.frac (3289069011389987743659517586409550888711742936140235063361000538251229939875642016158123393704172914715164353488434353003628) (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P08LogH1 = N3.frac (716914138257065063864415230293806374936410267866339183457861554998529707123888189284218522825062123) (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785) := rfl
  have hInt19 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19382313731489144080681 : Int) * (716914138257065063864415230293806374936410267866339183457861554998529707123888189284218522825062123 : Int) * (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 : Int) = (13895454746238618902184610662726332406237037807511621628548367512622437920220675503170018201478401282319687740141549145763 : Int) * 1534456982854774124808489 * 2134418620553615048426736737010638077868992614660485623073232589864386023037421817843069210628346785 := rfl
  have hBridge23 : ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH1) = N3.frac (13895454746238618902184610662726332406237037807511621628548367512622437920220675503170018201478401282319687740141549145763) (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 + (13895454746238618902184610662726332406237037807511621628548367512622437920220675503170018201478401282319687740141549145763 : Int) * 1) * (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 : Int) = (3289069011389987743659517586409550888711742936140235063361000538251229939875642016158123393704172914715164353488434353003628 : Int) * 1 * 3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH1)) = N3.frac (3289069011389987743659517586409550888711742936140235063361000538251229939875642016158123393704172914715164353488434353003628) (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3289069011389987743659517586409550888711742936140235063361000538251229939875642016158123393704172914715164353488434353003628 : Int) * 3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 = (3289069011389987743659517586409550888711742936140235063361000538251229939875642016158123393704172914715164353488434353003628 : Int) * 3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P08LogY ^ 2) * q11EdgeS004G039082P08LogH1)) = q11EdgeS004G039082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 0 5 q11EdgeS004G039082P08LogH1 q11EdgeS004G039082P08LogH0 q11EdgeS004G039082P08LogH1_exact hBridge32
theorem q11EdgeS004G039082P08LogP0_exact : (q11EdgeS004G039082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P08LogP0 := by
  have hBridge1 : q11EdgeS004G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P08LogP1_exact : (q11EdgeS004G039082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P08LogP1 := by
  have hBridge1 : q11EdgeS004G039082P08LogP1 = N3.frac (19382313731489144080681) (1534456982854774124808489) := rfl
  have hBridge2 : q11EdgeS004G039082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt4 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge8 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge10 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19382313731489144080681 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1 * 1534456982854774124808489 := rfl
  have hBridge15 : (q11EdgeS004G039082P08LogP0 * (q11EdgeS004G039082P08LogY ^ 2)) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19382313731489144080681 : Int) * 1534456982854774124808489 = (19382313731489144080681 : Int) * 1534456982854774124808489 := rfl
  have hBridge19 : (q11EdgeS004G039082P08LogP0 * (q11EdgeS004G039082P08LogY ^ 2)) = q11EdgeS004G039082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 0 q11EdgeS004G039082P08LogP0 q11EdgeS004G039082P08LogP1 q11EdgeS004G039082P08LogP0_exact hBridge19
theorem q11EdgeS004G039082P08LogP2_exact : (q11EdgeS004G039082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P08LogP2 := by
  have hBridge1 : q11EdgeS004G039082P08LogP2 = N3.frac (375674085585872628424080698193287260637423761) (2354558232231776572421289522282514330130926463121) := rfl
  have hBridge2 : q11EdgeS004G039082P08LogP1 = N3.frac (19382313731489144080681) (1534456982854774124808489) := rfl
  have hBridge3 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt4 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge8 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge10 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge9.trans hBridge8
  have hInt11 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2354558232231776572421289522282514330130926463121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19382313731489144080681 : Int) * (19382313731489144080681 : Int) * (2354558232231776572421289522282514330130926463121 : Int) = (375674085585872628424080698193287260637423761 : Int) * 1534456982854774124808489 * 1534456982854774124808489 := rfl
  have hBridge15 : (q11EdgeS004G039082P08LogP1 * (q11EdgeS004G039082P08LogY ^ 2)) = N3.frac (375674085585872628424080698193287260637423761) (2354558232231776572421289522282514330130926463121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2354558232231776572421289522282514330130926463121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2354558232231776572421289522282514330130926463121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (375674085585872628424080698193287260637423761 : Int) * 2354558232231776572421289522282514330130926463121 = (375674085585872628424080698193287260637423761 : Int) * 2354558232231776572421289522282514330130926463121 := rfl
  have hBridge19 : (q11EdgeS004G039082P08LogP1 * (q11EdgeS004G039082P08LogY ^ 2)) = q11EdgeS004G039082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 1 q11EdgeS004G039082P08LogP1 q11EdgeS004G039082P08LogP2 q11EdgeS004G039082P08LogP1_exact hBridge19
theorem q11EdgeS004G039082P08LogP3_exact : (q11EdgeS004G039082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P08LogP3 := by
  have hBridge1 : q11EdgeS004G039082P08LogP3 = N3.frac (7281432987615686980750697187755476626800426490045803774638570461241) (3612968320986242456082416168183815810004183697100361161897893686246234169) := rfl
  have hBridge2 : q11EdgeS004G039082P08LogP2 = N3.frac (375674085585872628424080698193287260637423761) (2354558232231776572421289522282514330130926463121) := rfl
  have hBridge3 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt4 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge8 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge10 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge9.trans hBridge8
  have hInt11 : (2354558232231776572421289522282514330130926463121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3612968320986242456082416168183815810004183697100361161897893686246234169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (375674085585872628424080698193287260637423761 : Int) * (19382313731489144080681 : Int) * (3612968320986242456082416168183815810004183697100361161897893686246234169 : Int) = (7281432987615686980750697187755476626800426490045803774638570461241 : Int) * 2354558232231776572421289522282514330130926463121 * 1534456982854774124808489 := rfl
  have hBridge15 : (q11EdgeS004G039082P08LogP2 * (q11EdgeS004G039082P08LogY ^ 2)) = N3.frac (7281432987615686980750697187755476626800426490045803774638570461241) (3612968320986242456082416168183815810004183697100361161897893686246234169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3612968320986242456082416168183815810004183697100361161897893686246234169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3612968320986242456082416168183815810004183697100361161897893686246234169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7281432987615686980750697187755476626800426490045803774638570461241 : Int) * 3612968320986242456082416168183815810004183697100361161897893686246234169 = (7281432987615686980750697187755476626800426490045803774638570461241 : Int) * 3612968320986242456082416168183815810004183697100361161897893686246234169 := rfl
  have hBridge19 : (q11EdgeS004G039082P08LogP2 * (q11EdgeS004G039082P08LogY ^ 2)) = q11EdgeS004G039082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 2 q11EdgeS004G039082P08LogP2 q11EdgeS004G039082P08LogP3 q11EdgeS004G039082P08LogP2_exact hBridge19
theorem q11EdgeS004G039082P08LogP4_exact : (q11EdgeS004G039082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P08LogP4 := by
  have hBridge1 : q11EdgeS004G039082P08LogP4 = N3.frac (141131018580781552562769753256389620013237933619110194862040968098049740851478771087385121) (5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641) := rfl
  have hBridge2 : q11EdgeS004G039082P08LogP3 = N3.frac (7281432987615686980750697187755476626800426490045803774638570461241) (3612968320986242456082416168183815810004183697100361161897893686246234169) := rfl
  have hBridge3 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt4 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge8 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge10 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge9.trans hBridge8
  have hInt11 : (3612968320986242456082416168183815810004183697100361161897893686246234169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7281432987615686980750697187755476626800426490045803774638570461241 : Int) * (19382313731489144080681 : Int) * (5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641 : Int) = (141131018580781552562769753256389620013237933619110194862040968098049740851478771087385121 : Int) * 3612968320986242456082416168183815810004183697100361161897893686246234169 * 1534456982854774124808489 := rfl
  have hBridge15 : (q11EdgeS004G039082P08LogP3 * (q11EdgeS004G039082P08LogY ^ 2)) = N3.frac (141131018580781552562769753256389620013237933619110194862040968098049740851478771087385121) (5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141131018580781552562769753256389620013237933619110194862040968098049740851478771087385121 : Int) * 5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641 = (141131018580781552562769753256389620013237933619110194862040968098049740851478771087385121 : Int) * 5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641 := rfl
  have hBridge19 : (q11EdgeS004G039082P08LogP3 * (q11EdgeS004G039082P08LogY ^ 2)) = q11EdgeS004G039082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 3 q11EdgeS004G039082P08LogP3 q11EdgeS004G039082P08LogP4 q11EdgeS004G039082P08LogP3_exact hBridge19
theorem q11EdgeS004G039082P08LogP5_exact : (q11EdgeS004G039082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P08LogP5 := by
  have hBridge1 : q11EdgeS004G039082P08LogP5 = N3.frac (2735445679377331821288139949795602385972123909326272241966858066130390245390288406059837305286323088727742947401) (8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449) := rfl
  have hBridge2 : q11EdgeS004G039082P08LogP4 = N3.frac (141131018580781552562769753256389620013237933619110194862040968098049740851478771087385121) (5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641) := rfl
  have hBridge3 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt4 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge8 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge10 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge9.trans hBridge8
  have hInt11 : (5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141131018580781552562769753256389620013237933619110194862040968098049740851478771087385121 : Int) * (19382313731489144080681 : Int) * (8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449 : Int) = (2735445679377331821288139949795602385972123909326272241966858066130390245390288406059837305286323088727742947401 : Int) * 5543944468970428697212303213014644358101279518598663956034370363284119540356939786605374573060641 * 1534456982854774124808489 := rfl
  have hBridge15 : (q11EdgeS004G039082P08LogP4 * (q11EdgeS004G039082P08LogY ^ 2)) = N3.frac (2735445679377331821288139949795602385972123909326272241966858066130390245390288406059837305286323088727742947401) (8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2735445679377331821288139949795602385972123909326272241966858066130390245390288406059837305286323088727742947401 : Int) * 8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449 = (2735445679377331821288139949795602385972123909326272241966858066130390245390288406059837305286323088727742947401 : Int) * 8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449 := rfl
  have hBridge19 : (q11EdgeS004G039082P08LogP4 * (q11EdgeS004G039082P08LogY ^ 2)) = q11EdgeS004G039082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 4 q11EdgeS004G039082P08LogP4 q11EdgeS004G039082P08LogP5 q11EdgeS004G039082P08LogP4_exact hBridge19
theorem q11EdgeS004G039082P08LogP6_exact : (q11EdgeS004G039082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P08LogP6 := by
  have hBridge1 : q11EdgeS004G039082P08LogP6 = N3.frac (53019266353137909151988191510607629369995098453910950114638806779964776465644005666480890830304730837320770298767289281037543483260081) (13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561) := rfl
  have hBridge2 : q11EdgeS004G039082P08LogP5 = N3.frac (2735445679377331821288139949795602385972123909326272241966858066130390245390288406059837305286323088727742947401) (8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449) := rfl
  have hBridge3 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hInt4 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge8 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge10 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge9.trans hBridge8
  have hInt11 : (8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2735445679377331821288139949795602385972123909326272241966858066130390245390288406059837305286323088727742947401 : Int) * (19382313731489144080681 : Int) * (13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561 : Int) = (53019266353137909151988191510607629369995098453910950114638806779964776465644005666480890830304730837320770298767289281037543483260081 : Int) * 8506944302970776947421644092848894951442872463201879069434940703217162342741354131571307468838167567358038092852708581449 * 1534456982854774124808489 := rfl
  have hBridge15 : (q11EdgeS004G039082P08LogP5 * (q11EdgeS004G039082P08LogY ^ 2)) = N3.frac (53019266353137909151988191510607629369995098453910950114638806779964776465644005666480890830304730837320770298767289281037543483260081) (13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53019266353137909151988191510607629369995098453910950114638806779964776465644005666480890830304730837320770298767289281037543483260081 : Int) * 13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561 = (53019266353137909151988191510607629369995098453910950114638806779964776465644005666480890830304730837320770298767289281037543483260081 : Int) * 13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561 := rfl
  have hBridge19 : (q11EdgeS004G039082P08LogP5 * (q11EdgeS004G039082P08LogY ^ 2)) = q11EdgeS004G039082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08LogY ^ 2) 5 q11EdgeS004G039082P08LogP5 q11EdgeS004G039082P08LogP6 q11EdgeS004G039082P08LogP5_exact hBridge19
def q11EdgeS004G039082P08LogPositive : QI := ⟨((62048880251 : Rat) / 274877906944), ((15512220063 : Rat) / 68719476736)⟩
theorem q11EdgeS004G039082P08LogPositive_exact : logPos q11EdgeS004G039082P08LogArgument q11EdgeS004G039082P08LogK = q11EdgeS004G039082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P08LogArgument q11EdgeS004G039082P08LogK q11EdgeS004G039082P08LogDown q11EdgeS004G039082P08LogUp q11EdgeS004G039082P08LogY q11EdgeS004G039082P08LogH0 q11EdgeS004G039082P08LogP6 q11EdgeS004G039082P08LogPositive
    q11EdgeS004G039082P08LogDown_exact q11EdgeS004G039082P08LogUp_exact q11EdgeS004G039082P08LogY_exact q11EdgeS004G039082P08LogH0_exact q11EdgeS004G039082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P08LogDown = N3.frac (688976192179) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G039082P08LogUp = N3.frac (1377952384359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P08LogY = N3.frac (139220378291) (1238732006067) := rfl
  have hBridge7 : q11EdgeS004G039082P08LogH0 = N3.frac (3289069011389987743659517586409550888711742936140235063361000538251229939875642016158123393704172914715164353488434353003628) (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865) := rfl
  have hBridge8 : q11EdgeS004G039082P08LogP6 = N3.frac (53019266353137909151988191510607629369995098453910950114638806779964776465644005666480890830304730837320770298767289281037543483260081) (13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (688976192179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688976192178 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1238732006067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1238732006066 rfl
  have hInt15 : (0 : Int) * 1238732006067 ≤ (139220378291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139220378291 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G039082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139220378291 : Int) * (3289069011389987743659517586409550888711742936140235063361000538251229939875642016158123393704172914715164353488434353003628 : Int) * (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 : Int) = (457905431990919481402131575082504955181864093223390580946780848831590847825512066986027873344151680931921261806898276118484922255439748 : Int) * 1238732006067 * 3275173556643749124757332975746824556305505898332723441732452170738607501955421340654953375502694513432844665748292803857865 := rfl
  have hBridge21 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0) = N3.frac (457905431990919481402131575082504955181864093223390580946780848831590847825512066986027873344151680931921261806898276118484922255439748) (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (457905431990919481402131575082504955181864093223390580946780848831590847825512066986027873344151680931921261806898276118484922255439748 : Int) * (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 : Int) = (915810863981838962804263150165009910363728186446781161893561697663181695651024133972055746688303361863842523613796552236969844510879496 : Int) * 1 * 4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) = N3.frac (915810863981838962804263150165009910363728186446781161893561697663181695651024133972055746688303361863842523613796552236969844510879496) (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (16169837900041856325464187205733639351081917670281911202761269401975176037900271310530778557840354739812927289947605940576518505560267805239134626644244443587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139220378291 : Int) * (53019266353137909151988191510607629369995098453910950114638806779964776465644005666480890830304730837320770298767289281037543483260081 : Int) * (16169837900041856325464187205733639351081917670281911202761269401975176037900271310530778557840354739812927289947605940576518505560267805239134626644244443587 : Int) = (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571 : Int) * 1238732006067 * 13053540088450147900302196031587313500774733082766575489788312488439375240599727564810008478135733397509253629726982243958271225305745133983120561 := rfl
  have hBridge31 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) = N3.frac (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571) (16169837900041856325464187205733639351081917670281911202761269401975176037900271310530778557840354739812927289947605940576518505560267805239134626644244443587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1238732006067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (139220378291 : Int) * (139220378291 : Int) * (1534456982854774124808489 : Int) = (19382313731489144080681 : Int) * 1238732006067 * 1238732006067 := rfl
  have hBridge36 : (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) = N3.frac (19382313731489144080681) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G039082P08LogY ^ 2) = (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogY) := pow_two q11EdgeS004G039082P08LogY
  have hBridge38 : (q11EdgeS004G039082P08LogY ^ 2) = N3.frac (19382313731489144080681) (1534456982854774124808489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1534456982854774124808489 - (19382313731489144080681 : Int) * 1) * (1534456982854774124808489 : Int) = (1515074669123284980727808 : Int) * 1 * 1534456982854774124808489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2)) = N3.frac (1515074669123284980727808) (1534456982854774124808489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16169837900041856325464187205733639351081917670281911202761269401975176037900271310530778557840354739812927289947605940576518505560267805239134626644244443587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1534456982854774124808489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15965590485700624924955477740468400404685748585054495012573334443315947908880550742131724784964764664542764397276389744907156448119281768603160564274051416064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1515074669123284980727808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571 : Int) * 1534456982854774124808489 * (15965590485700624924955477740468400404685748585054495012573334443315947908880550742131724784964764664542764397276389744907156448119281768603160564274051416064 : Int) = (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571 : Int) * 16169837900041856325464187205733639351081917670281911202761269401975176037900271310530778557840354739812927289947605940576518505560267805239134626644244443587 * (1515074669123284980727808 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))) = N3.frac (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571) (15965590485700624924955477740468400404685748585054495012573334443315947908880550742131724784964764664542764397276389744907156448119281768603160564274051416064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15965590485700624924955477740468400404685748585054495012573334443315947908880550742131724784964764664542764397276389744907156448119281768603160564274051416064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571 : Int) * (7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032 : Int) = (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571 : Int) * 1 * 15965590485700624924955477740468400404685748585054495012573334443315947908880550742131724784964764664542764397276389744907156448119281768603160564274051416064 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2)))) = N3.frac (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571) (7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS004G039082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G039082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS004G039082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G039082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1377952384359 : Int) * 549755813888 - (688976192179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G039082P08LogUp - q11EdgeS004G039082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1377952384358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (688976192179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1377952384358 : Int) = (1 : Int) * 1099511627776 * (688976192179 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G039082P08LogUp - q11EdgeS004G039082P08LogDown) / q11EdgeS004G039082P08LogDown) = N3.frac (1) (1377952384358) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((915810863981838962804263150165009910363728186446781161893561697663181695651024133972055746688303361863842523613796552236969844510879496 : Int) * 7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032 - (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571 : Int) * 4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955) * (93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 : Int) = (21023058207895617641107973492063229871683777323151401537938591418733307919143159220549785651120111440767337914841987180593586204812278518876202753142721242653 : Int) * 4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 * 7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) = N3.frac (21023058207895617641107973492063229871683777323151401537938591418733307919143159220549785651120111440767337914841987180593586204812278518876202753142721242653) (93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G039082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21023058207895617641107973492063229871683777323151401537938591418733307919143159220549785651120111440767337914841987180593586204812278518876202753142721242653 : Int) * 1 + (0 : Int) * 93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040) * (93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 : Int) = (21023058207895617641107973492063229871683777323151401537938591418733307919143159220549785651120111440767337914841987180593586204812278518876202753142721242653 : Int) * 93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) + ((q11EdgeS004G039082P08LogK : Rat) * L2.lo)) = N3.frac (21023058207895617641107973492063229871683777323151401537938591418733307919143159220549785651120111440767337914841987180593586204812278518876202753142721242653) (93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((915810863981838962804263150165009910363728186446781161893561697663181695651024133972055746688303361863842523613796552236969844510879496 : Int) * 7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032 + (7381362318395147707032587036871748900161439611569271703387244496735551779202212433824017200117697713978730821905899104682676216712830302759301571 : Int) * 4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955) * (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Int) = (63069174624203548285611580815681970707632354392465505386625623275437030872200966286193511823728015526310252584504472699314171551764622891798506380621314837929 : Int) * 4057062310038902608966526531615554640137416515558995459608757063354164067983374702515732978496805909188542151488782828603353268185666955 * 7982795242850312462477738870234200202342874292527247506286667221657973954440275371065862392482382332271382198638194872453578224059640884301580282137025708032 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) = N3.frac (63069174624203548285611580815681970707632354392465505386625623275437030872200966286193511823728015526310252584504472699314171551764622891798506380621314837929) (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1377952384358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((63069174624203548285611580815681970707632354392465505386625623275437030872200966286193511823728015526310252584504472699314171551764622891798506380621314837929 : Int) * 1377952384358 + (1 : Int) * 279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120) * (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Int) = (63069174624406311339452468660839676107626595756529985420141331326725840769420633308592428653040234314011924760451228590962890678568378826550996932797872262569 : Int) * 279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 * 1377952384358 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) + ((q11EdgeS004G039082P08LogUp - q11EdgeS004G039082P08LogDown) / q11EdgeS004G039082P08LogDown)) = N3.frac (63069174624406311339452468660839676107626595756529985420141331326725840769420633308592428653040234314011924760451228590962890678568378826550996932797872262569) (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G039082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((63069174624406311339452468660839676107626595756529985420141331326725840769420633308592428653040234314011924760451228590962890678568378826550996932797872262569 : Int) * 1 + (0 : Int) * 279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120) * (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Int) = (63069174624406311339452468660839676107626595756529985420141331326725840769420633308592428653040234314011924760451228590962890678568378826550996932797872262569 : Int) * 279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) + ((q11EdgeS004G039082P08LogUp - q11EdgeS004G039082P08LogDown) / q11EdgeS004G039082P08LogDown)) + ((q11EdgeS004G039082P08LogK : Rat) * L2.hi)) = N3.frac (63069174624406311339452468660839676107626595756529985420141331326725840769420633308592428653040234314011924760451228590962890678568378826550996932797872262569) (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (248195521004 : Int) * 93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 ≤ (21023058207895617641107973492063229871683777323151401537938591418733307919143159220549785651120111440767337914841987180593586204812278518876202753142721242653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38904545968202310518638114534225372235935657037727211661394629883519494994424872402388916354378929622947378700178469505424277570068665506554681709597523181568 rfl
  have hInt114 : (21023058207895617641107973492063229871683777323151401537938591418733307919143159220549785651120111440767337914841987180593586204812278518876202753142721242653 : Int) * 1099511627776 < ((248195521004 : Int)+1) * 93132611166586978728906953486065669027333533412817887573344450919343029468469879329101727912294460543166125650778940178625079280695810316851769958265299927040 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54228065198384668210268838951840296791397876375090675911949821035823534474045006926712811557915530920218746950600470673200801710627144810297088248667776745471 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) + ((q11EdgeS004G039082P08LogK : Rat) * L2.lo))) = N3.frac (248195521004) 1099511627776 := root129_rdn_cert (248195521004 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((248195521008 : Int)-1) * 279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 < (63069174624406311339452468660839676107626595756529985420141331326725840769420633308592428653040234314011924760451228590962890678568378826550996932797872262569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69573031639966909563908227495926320182083195827011698828020877625956876052796826165777055886339810692451237257267222236123083683287015110871529444125603528703 rfl
  have hInt118 : (63069174624406311339452468660839676107626595756529985420141331326725840769420633308592428653040234314011924760451228590962890678568378826550996932797872262569 : Int) * 1099511627776 ≤ (248195521008 : Int) * 279397833499760936186720860458197007082000600238453662720033352758029088405409637987305183736883381629498376952336820535875237842087430950555309874795899781120 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209824801859794026622812632962270686899917404411441963892012475132072212352612811821528127850543570937047139695069598299752154158800415839683780430670296252416 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) + ((q11EdgeS004G039082P08LogUp - q11EdgeS004G039082P08LogDown) / q11EdgeS004G039082P08LogDown)) + ((q11EdgeS004G039082P08LogK : Rat) * L2.hi))) = N3.frac (248195521008) 1099511627776 := root129_rup_cert (248195521008 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G039082P08LogPositive.lo = N3.frac (62048880251) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G039082P08LogPositive.hi = N3.frac (15512220063) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (248195521004 : Int) * 274877906944 = (62048880251 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) - ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) + ((q11EdgeS004G039082P08LogK : Rat) * L2.lo))) = q11EdgeS004G039082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (248195521008 : Int) * 68719476736 = (15512220063 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogH0)) + ((2 : Rat) * ((q11EdgeS004G039082P08LogY * q11EdgeS004G039082P08LogP6) / ((1 : Rat) - (q11EdgeS004G039082P08LogY ^ 2))))) + ((q11EdgeS004G039082P08LogUp - q11EdgeS004G039082P08LogDown) / q11EdgeS004G039082P08LogDown)) + ((q11EdgeS004G039082P08LogK : Rat) * L2.hi))) = q11EdgeS004G039082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G039082P08LogValue : QI := ⟨((62048880251 : Rat) / 274877906944), ((15512220063 : Rat) / 68719476736)⟩
theorem q11EdgeS004G039082P08LogValue_exact : logI q11EdgeS004G039082P08LogArgument = q11EdgeS004G039082P08LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P08LogArgument q11EdgeS004G039082P08LogK q11EdgeS004G039082P08LogPositive q11EdgeS004G039082P08LogValue q11EdgeS004G039082P08LogK_exact q11EdgeS004G039082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P08LogArgument = N3.frac (64493180715428616567856302609090649117528721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (64493180715428616567856302609090649117528721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64493180715428616567856302609090649117528720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P08LogPositive.lo = N3.frac (62048880251) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G039082P08LogPositive.hi = N3.frac (15512220063) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G039082P08LogValue.lo = N3.frac (62048880251) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G039082P08LogValue.hi = N3.frac (15512220063) (68719476736) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (62048880251 : Int) * 274877906944 = (62048880251 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G039082P08LogPositive.lo = q11EdgeS004G039082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15512220063 : Int) * 68719476736 = (15512220063 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G039082P08LogPositive.hi = q11EdgeS004G039082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P08AtanMagnitude : Rat := ((2738466317754280356311 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082P08AtanReduced : Rat := ((2738466317754280356311 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082P08AtanRatio : Rat := ((3404429335667121425244 : Rat) / 32936210059154280356311)
def q11EdgeS004G039082P08AtanDown : Rat := ((56825142203 : Rat) / 549755813888)
def q11EdgeS004G039082P08AtanUp : Rat := ((113650284407 : Rat) / 1099511627776)
def q11EdgeS004G039082P08AtanIndex : Nat := 1
theorem q11EdgeS004G039082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P08AtanArgument = q11EdgeS004G039082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P08AtanArgument = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (2738466317754280356311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2738466317754280356311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P08AtanMagnitude = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2738466317754280356311 : Int) * 7549435935350000000000 = (2738466317754280356311 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P08AtanArgument = q11EdgeS004G039082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P08AtanMagnitude = q11EdgeS004G039082P08AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P08AtanMagnitude = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (2738466317754280356311 : Int) * 1 ≤ (1 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4810969617595719643689 rfl
  have hBridge6 : q11EdgeS004G039082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P08AtanReduced = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2738466317754280356311 : Int) * 7549435935350000000000 = (2738466317754280356311 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P08AtanMagnitude = q11EdgeS004G039082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P08AtanIndex_exact : atIdx q11EdgeS004G039082P08AtanReduced = q11EdgeS004G039082P08AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P08AtanReduced = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt12 : (1 : Int) * 7549435935350000000000 ≤ (2738466317754280356311 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14358294606684242850488 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2738466317754280356311 : Int) * 8 < (3 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740577264015757149511 rfl
  have hBridge25 : q11EdgeS004G039082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G039082P08AtanIndex]
theorem q11EdgeS004G039082P08AtanRatio_exact : (q11EdgeS004G039082P08AtanReduced - (q11EdgeS004G039082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P08AtanReduced * ((q11EdgeS004G039082P08AtanIndex : Rat) / 4)) = q11EdgeS004G039082P08AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P08AtanReduced = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G039082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G039082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G039082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2738466317754280356311 : Int) * 4 - (1 : Int) * 7549435935350000000000) * (7549435935350000000000 : Int) = (851107333916780356311 : Int) * 7549435935350000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082P08AtanReduced - ((q11EdgeS004G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (851107333916780356311) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2738466317754280356311 : Int) * (1 : Int) * (30197743741400000000000 : Int) = (2738466317754280356311 : Int) * 7549435935350000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082P08AtanReduced * ((q11EdgeS004G039082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (2738466317754280356311) (30197743741400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30197743741400000000000 + (2738466317754280356311 : Int) * 1) * (30197743741400000000000 : Int) = (32936210059154280356311 : Int) * 1 * 30197743741400000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P08AtanReduced * ((q11EdgeS004G039082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (32936210059154280356311) (30197743741400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30197743741400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32936210059154280356311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32936210059154280356311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (851107333916780356311 : Int) * 30197743741400000000000 * (32936210059154280356311 : Int) = (3404429335667121425244 : Int) * 7549435935350000000000 * (32936210059154280356311 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P08AtanReduced - ((q11EdgeS004G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P08AtanReduced * ((q11EdgeS004G039082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3404429335667121425244) (32936210059154280356311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P08AtanRatio = N3.frac (3404429335667121425244) (32936210059154280356311) := rfl
  have hInt35 : (32936210059154280356311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32936210059154280356311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3404429335667121425244 : Int) * 32936210059154280356311 = (3404429335667121425244 : Int) * 32936210059154280356311 := rfl
  have hBridge38 : ((q11EdgeS004G039082P08AtanReduced - ((q11EdgeS004G039082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P08AtanReduced * ((q11EdgeS004G039082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P08AtanDown_exact : rdn q11EdgeS004G039082P08AtanRatio = q11EdgeS004G039082P08AtanDown := by
  have hBridge1 : q11EdgeS004G039082P08AtanRatio = N3.frac (3404429335667121425244) (32936210059154280356311) := rfl
  have hInt2 : 0 < (32936210059154280356311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113650284406 : Int) * 32936210059154280356311 ≤ (3404429335667121425244 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29080926827271370991078 rfl
  have hInt4 : (3404429335667121425244 : Int) * 1099511627776 < ((113650284406 : Int)+1) * 32936210059154280356311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3855283231882909365232 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P08AtanRatio) = N3.frac (113650284406) 1099511627776 := root129_rdn_cert (113650284406 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113650284406 : Int) * 549755813888 = (56825142203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P08AtanRatio) = q11EdgeS004G039082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P08AtanUp_exact : rup q11EdgeS004G039082P08AtanRatio = q11EdgeS004G039082P08AtanUp := by
  have hBridge1 : q11EdgeS004G039082P08AtanRatio = N3.frac (3404429335667121425244) (32936210059154280356311) := rfl
  have hInt2 : 0 < (32936210059154280356311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113650284407 : Int)-1) * 32936210059154280356311 < (3404429335667121425244 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29080926827271370991077 rfl
  have hInt4 : (3404429335667121425244 : Int) * 1099511627776 ≤ (113650284407 : Int) * 32936210059154280356311 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3855283231882909365233 rfl
  have hBridge5 : (rup q11EdgeS004G039082P08AtanRatio) = N3.frac (113650284407) 1099511627776 := root129_rup_cert (113650284407 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P08AtanUp = N3.frac (113650284407) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113650284407 : Int) * 1099511627776 = (113650284407 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P08AtanRatio) = q11EdgeS004G039082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P08AtanH0 : Rat := ((8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G039082P08AtanH1 : Rat := ((9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G039082P08AtanH2 : Rat := ((18986839272066619644403280833811497184652770029172935985872209828204534637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G039082P08AtanH3 : Rat := ((8968551320423751295861749925975035569906086816975 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G039082P08AtanH4 : Rat := ((3295484132862709685203103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G039082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P08AtanP1 : Rat := ((3229096786391171693209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G039082P08AtanP2 : Rat := ((10427066055881792310783735146115996016717681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G039082P08AtanP3 : Rat := ((33670005492536365030952642413161353547695463168252220747297928329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G039082P08AtanP4 : Rat := ((108723706533722276368443748055710453667322152237158936719874975394527220530032858017761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G039082P08AtanP5 : Rat := ((351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G039082P08AtanP6 : Rat := ((1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G039082P08AtanH6_exact : hsum (-q11EdgeS004G039082P08AtanDown ^ 2) 6 0 = q11EdgeS004G039082P08AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge8 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (-3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P08AtanH5_exact : hsum (-q11EdgeS004G039082P08AtanDown ^ 2) 5 1 = q11EdgeS004G039082P08AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge8 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (-3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3229096786391171693209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH6)) = q11EdgeS004G039082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P08AtanDown ^ 2) 5 0 q11EdgeS004G039082P08AtanH6 q11EdgeS004G039082P08AtanH5 q11EdgeS004G039082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e70b5b9e68d0a92d : q11EdgeS004G039082P08AtanH4 = N3.frac (3295484132862709685203103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanH4_exact : hsum (-q11EdgeS004G039082P08AtanDown ^ 2) 4 2 = q11EdgeS004G039082P08AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge8 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (-3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P08AtanH4 = N3.frac (3295484132862709685203103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e70b5b9e68d0a92d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3229096786391171693209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3229096786391171693209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH5) = N3.frac (-3229096786391171693209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3229096786391171693209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295484132862709685203103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH5)) = N3.frac (3295484132862709685203103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295484132862709685203103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295484132862709685203103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH5)) = q11EdgeS004G039082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P08AtanDown ^ 2) 4 1 q11EdgeS004G039082P08AtanH5 q11EdgeS004G039082P08AtanH4 q11EdgeS004G039082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f47ab4e66c701ce1 : q11EdgeS004G039082P08AtanH3 = N3.frac (8968551320423751295861749925975035569906086816975) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanH3_exact : hsum (-q11EdgeS004G039082P08AtanDown ^ 2) 3 3 = q11EdgeS004G039082P08AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge8 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (-3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P08AtanH3 = N3.frac (8968551320423751295861749925975035569906086816975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f47ab4e66c701ce1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P08AtanH4 = N3.frac (3295484132862709685203103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e70b5b9e68d0a92d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3229096786391171693209 : Int) * (3295484132862709685203103 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10641437223030072931935710922423659173570827527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH4) = N3.frac (-10641437223030072931935710922423659173570827527) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10641437223030072931935710922423659173570827527 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8968551320423751295861749925975035569906086816975 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH4)) = N3.frac (8968551320423751295861749925975035569906086816975) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8968551320423751295861749925975035569906086816975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8968551320423751295861749925975035569906086816975 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH4)) = q11EdgeS004G039082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P08AtanDown ^ 2) 3 2 q11EdgeS004G039082P08AtanH4 q11EdgeS004G039082P08AtanH3 q11EdgeS004G039082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_615080f7d1253932 : q11EdgeS004G039082P08AtanH2 = N3.frac (18986839272066619644403280833811497184652770029172935985872209828204534637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanH2_exact : hsum (-q11EdgeS004G039082P08AtanDown ^ 2) 2 4 = q11EdgeS004G039082P08AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge8 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (-3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P08AtanH2 = N3.frac (18986839272066619644403280833811497184652770029172935985872209828204534637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_615080f7d1253932
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P08AtanH3 = N3.frac (8968551320423751295861749925975035569906086816975) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f47ab4e66c701ce1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3229096786391171693209 : Int) * (8968551320423751295861749925975035569906086816975 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28960320247364634873172483284083473908340808336675109007661464033422775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH3) = N3.frac (-28960320247364634873172483284083473908340808336675109007661464033422775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28960320247364634873172483284083473908340808336675109007661464033422775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18986839272066619644403280833811497184652770029172935985872209828204534637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH3)) = N3.frac (18986839272066619644403280833811497184652770029172935985872209828204534637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18986839272066619644403280833811497184652770029172935985872209828204534637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18986839272066619644403280833811497184652770029172935985872209828204534637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH3)) = q11EdgeS004G039082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P08AtanDown ^ 2) 2 3 q11EdgeS004G039082P08AtanH3 q11EdgeS004G039082P08AtanH2 q11EdgeS004G039082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d97422f7a09c446f : q11EdgeS004G039082P08AtanH1 = N3.frac (9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanH1_exact : hsum (-q11EdgeS004G039082P08AtanDown ^ 2) 1 5 = q11EdgeS004G039082P08AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge8 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (-3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P08AtanH1 = N3.frac (9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d97422f7a09c446f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P08AtanH2 = N3.frac (18986839272066619644403280833811497184652770029172935985872209828204534637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_615080f7d1253932
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3229096786391171693209 : Int) * (18986839272066619644403280833811497184652770029172935985872209828204534637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-61310341677156015138368533651266318533007088918051414411207359858444274968159675500327178180133 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH2) = N3.frac (-61310341677156015138368533651266318533007088918051414411207359858444274968159675500327178180133) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-61310341677156015138368533651266318533007088918051414411207359858444274968159675500327178180133 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH2)) = N3.frac (9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH2)) = q11EdgeS004G039082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P08AtanDown ^ 2) 1 4 q11EdgeS004G039082P08AtanH2 q11EdgeS004G039082P08AtanH1 q11EdgeS004G039082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7d2633c961462f87 : q11EdgeS004G039082P08AtanH0 = N3.frac (8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanH0_exact : hsum (-q11EdgeS004G039082P08AtanDown ^ 2) 0 6 = q11EdgeS004G039082P08AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge8 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (-3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P08AtanH0 = N3.frac (8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7d2633c961462f87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P08AtanH1 = N3.frac (9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d97422f7a09c446f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3229096786391171693209 : Int) * (9575662418044137520667295804730892636022163705308253074998296769183211128456214681048583799990747 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-30920740741673040955792885926423282337378082150599510266808831709472655512049866917353946157406366376073049902522737123 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH1) = N3.frac (-30920740741673040955792885926423282337378082150599510266808831709472655512049866917353946157406366376073049902522737123) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-30920740741673040955792885926423282337378082150599510266808831709472655512049866917353946157406366376073049902522737123 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH1)) = N3.frac (8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P08AtanDown ^ 2)) * q11EdgeS004G039082P08AtanH1)) = q11EdgeS004G039082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P08AtanDown ^ 2) 0 5 q11EdgeS004G039082P08AtanH1 q11EdgeS004G039082P08AtanH0 q11EdgeS004G039082P08AtanH1_exact hBridge33
theorem q11EdgeS004G039082P08AtanP0_exact : (q11EdgeS004G039082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P08AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b885227832f3c684 : q11EdgeS004G039082P08AtanP1 = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanP1_exact : (q11EdgeS004G039082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P08AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P08AtanP1 = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b885227832f3c684
  have hBridge2 : q11EdgeS004G039082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge10 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3229096786391171693209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P08AtanP0 * (q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3229096786391171693209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3229096786391171693209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P08AtanP0 * (q11EdgeS004G039082P08AtanDown ^ 2)) = q11EdgeS004G039082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08AtanDown ^ 2) 0 q11EdgeS004G039082P08AtanP0 q11EdgeS004G039082P08AtanP1 q11EdgeS004G039082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a11e8db33516cb80 : q11EdgeS004G039082P08AtanP2 = N3.frac (10427066055881792310783735146115996016717681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanP2_exact : (q11EdgeS004G039082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P08AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P08AtanP2 = N3.frac (10427066055881792310783735146115996016717681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a11e8db33516cb80
  have hBridge2 : q11EdgeS004G039082P08AtanP1 = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b885227832f3c684
  have hBridge3 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge10 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3229096786391171693209 : Int) * (3229096786391171693209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10427066055881792310783735146115996016717681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P08AtanP1 * (q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (10427066055881792310783735146115996016717681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10427066055881792310783735146115996016717681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10427066055881792310783735146115996016717681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P08AtanP1 * (q11EdgeS004G039082P08AtanDown ^ 2)) = q11EdgeS004G039082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08AtanDown ^ 2) 1 q11EdgeS004G039082P08AtanP1 q11EdgeS004G039082P08AtanP2 q11EdgeS004G039082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e13099df5704f36e : q11EdgeS004G039082P08AtanP3 = N3.frac (33670005492536365030952642413161353547695463168252220747297928329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanP3_exact : (q11EdgeS004G039082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P08AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P08AtanP3 = N3.frac (33670005492536365030952642413161353547695463168252220747297928329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e13099df5704f36e
  have hBridge2 : q11EdgeS004G039082P08AtanP2 = N3.frac (10427066055881792310783735146115996016717681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a11e8db33516cb80
  have hBridge3 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge10 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10427066055881792310783735146115996016717681 : Int) * (3229096786391171693209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33670005492536365030952642413161353547695463168252220747297928329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P08AtanP2 * (q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (33670005492536365030952642413161353547695463168252220747297928329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33670005492536365030952642413161353547695463168252220747297928329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33670005492536365030952642413161353547695463168252220747297928329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P08AtanP2 * (q11EdgeS004G039082P08AtanDown ^ 2)) = q11EdgeS004G039082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08AtanDown ^ 2) 2 q11EdgeS004G039082P08AtanP2 q11EdgeS004G039082P08AtanP3 q11EdgeS004G039082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b07c409faad3e31a : q11EdgeS004G039082P08AtanP4 = N3.frac (108723706533722276368443748055710453667322152237158936719874975394527220530032858017761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanP4_exact : (q11EdgeS004G039082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P08AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P08AtanP4 = N3.frac (108723706533722276368443748055710453667322152237158936719874975394527220530032858017761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b07c409faad3e31a
  have hBridge2 : q11EdgeS004G039082P08AtanP3 = N3.frac (33670005492536365030952642413161353547695463168252220747297928329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e13099df5704f36e
  have hBridge3 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge10 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33670005492536365030952642413161353547695463168252220747297928329 : Int) * (3229096786391171693209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (108723706533722276368443748055710453667322152237158936719874975394527220530032858017761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P08AtanP3 * (q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (108723706533722276368443748055710453667322152237158936719874975394527220530032858017761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108723706533722276368443748055710453667322152237158936719874975394527220530032858017761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (108723706533722276368443748055710453667322152237158936719874975394527220530032858017761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P08AtanP3 * (q11EdgeS004G039082P08AtanDown ^ 2)) = q11EdgeS004G039082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08AtanDown ^ 2) 3 q11EdgeS004G039082P08AtanP3 q11EdgeS004G039082P08AtanP4 q11EdgeS004G039082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_48a734d7e73cda76 : q11EdgeS004G039082P08AtanP5 = N3.frac (351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanP5_exact : (q11EdgeS004G039082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P08AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P08AtanP5 = N3.frac (351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48a734d7e73cda76
  have hBridge2 : q11EdgeS004G039082P08AtanP4 = N3.frac (108723706533722276368443748055710453667322152237158936719874975394527220530032858017761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b07c409faad3e31a
  have hBridge3 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge10 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108723706533722276368443748055710453667322152237158936719874975394527220530032858017761 : Int) * (3229096786391171693209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P08AtanP4 * (q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P08AtanP4 * (q11EdgeS004G039082P08AtanDown ^ 2)) = q11EdgeS004G039082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08AtanDown ^ 2) 4 q11EdgeS004G039082P08AtanP4 q11EdgeS004G039082P08AtanP5 q11EdgeS004G039082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9f5dbb314f7d8719 : q11EdgeS004G039082P08AtanP6 = N3.frac (1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanP6_exact : (q11EdgeS004G039082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P08AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P08AtanP6 = N3.frac (1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9f5dbb314f7d8719
  have hBridge2 : q11EdgeS004G039082P08AtanP5 = N3.frac (351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_48a734d7e73cda76
  have hBridge3 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56825142203 : Int) * (56825142203 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3229096786391171693209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P08AtanDown ^ 2) = (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanDown) := pow_two q11EdgeS004G039082P08AtanDown
  have hBridge10 : (q11EdgeS004G039082P08AtanDown ^ 2) = N3.frac (3229096786391171693209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351079371372579439614700017772894363346974334838100582216809193972656508450906743946319875523359061765085049 : Int) * (3229096786391171693209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P08AtanP5 * (q11EdgeS004G039082P08AtanDown ^ 2)) = N3.frac (1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P08AtanP5 * (q11EdgeS004G039082P08AtanDown ^ 2)) = q11EdgeS004G039082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P08AtanDown ^ 2) 5 q11EdgeS004G039082P08AtanP5 q11EdgeS004G039082P08AtanP6 q11EdgeS004G039082P08AtanP5_exact hBridge19
def q11EdgeS004G039082P08AtanSeries : QI := ⟨((1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597 : Rat) / (45045 * 2 ^ 507)), ((1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G039082P08AtanShifted : QI := ⟨((626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G039082P08AtanPositive : QI := ⟨((626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G039082P08AtanValue : QI := ⟨((382604994553 : Rat) / 1099511627776), ((95651248639 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_e01866e96e9423c7 : q11EdgeS004G039082P08AtanSeries.lo = N3.frac (1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b532f7bbcd40c4a4 : q11EdgeS004G039082P08AtanSeries.hi = N3.frac (1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanSeries_exact : atser q11EdgeS004G039082P08AtanRatio = q11EdgeS004G039082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P08AtanRatio q11EdgeS004G039082P08AtanDown q11EdgeS004G039082P08AtanUp q11EdgeS004G039082P08AtanH0 q11EdgeS004G039082P08AtanP6 q11EdgeS004G039082P08AtanSeries
    q11EdgeS004G039082P08AtanDown_exact q11EdgeS004G039082P08AtanUp_exact q11EdgeS004G039082P08AtanH0_exact q11EdgeS004G039082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P08AtanDown = N3.frac (56825142203) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G039082P08AtanUp = N3.frac (113650284407) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P08AtanH0 = N3.frac (8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7d2633c961462f87
  have hBridge7 : q11EdgeS004G039082P08AtanP6 = N3.frac (1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9f5dbb314f7d8719
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56825142203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56825142203 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (56825142203 : Int) * (8706868153370766669159207046681424515077104898467817942817404713616058604535171558269873738525872526129204773227916779037 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (494769020958065829758104594874391607307866803364981631419713945314635020547092864513686675842587945891942894389982738298227254398511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanH0) = N3.frac (494769020958065829758104594874391607307866803364981631419713945314635020547092864513686675842587945891942894389982738298227254398511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56825142203 : Int) * (1133669269867428989140072127532538643120056508785326439306713645063553670468367369321281675261237770582414097964474444815220732241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (64420917471387835265889141332713259904889878713121893713379651613336906296887577374926850790937903487140371247863233168784394168428611866923 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanP6) = N3.frac (64420917471387835265889141332713259904889878713121893713379651613336906296887577374926850790937903487140371247863233168784394168428611866923) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (64420917471387835265889141332713259904889878713121893713379651613336906296887577374926850790937903487140371247863233168784394168428611866923 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (64420917471387835265889141332713259904889878713121893713379651613336906296887577374926850790937903487140371247863233168784394168428611866923 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanP6) / (13 : Rat)) = N3.frac (64420917471387835265889141332713259904889878713121893713379651613336906296887577374926850790937903487140371247863233168784394168428611866923) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((494769020958065829758104594874391607307866803364981631419713945314635020547092864513686675842587945891942894389982738298227254398511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (64420917471387835265889141332713259904889878713121893713379651613336906296887577374926850790937903487140371247863233168784394168428611866923 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanH0) - ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanP6) / (13 : Rat))) = N3.frac (1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((494769020958065829758104594874391607307866803364981631419713945314635020547092864513686675842587945891942894389982738298227254398511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (64420917471387835265889141332713259904889878713121893713379651613336906296887577374926850790937903487140371247863233168784394168428611866923 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1943951893590609680462115426508581815479394405410669101546408355366326632663017863079160345671781863996507586334559254153663974396937550872332095316738825987 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanH0) + ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanP6) / (13 : Rat))) = N3.frac (1943951893590609680462115426508581815479394405410669101546408355366326632663017863079160345671781863996507586334559254153663974396937550872332095316738825987) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((113650284407 : Int) * 549755813888 - (56825142203 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G039082P08AtanUp - q11EdgeS004G039082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1943951893590609680462115426508581815479394405410669101546408355366326632663017863079160345671781863996507586334559254153663974396937550872332095316738825987 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanH0) + ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P08AtanUp - q11EdgeS004G039082P08AtanDown)) = N3.frac (1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082P08AtanSeries.lo = N3.frac (1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e01866e96e9423c7
  have hBridge52 : q11EdgeS004G039082P08AtanSeries.hi = N3.frac (1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b532f7bbcd40c4a4
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanH0) - ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanP6) / (13 : Rat))) = q11EdgeS004G039082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanH0) + ((q11EdgeS004G039082P08AtanDown * q11EdgeS004G039082P08AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P08AtanUp - q11EdgeS004G039082P08AtanDown)) = q11EdgeS004G039082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e1e6ab6187e6c4c : q11EdgeS004G039082P08AtanShifted.lo = N3.frac (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f17d4877dcdf7c90 : q11EdgeS004G039082P08AtanShifted.hi = N3.frac (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanShifted_exact : atanS q11EdgeS004G039082P08AtanReduced = q11EdgeS004G039082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P08AtanReduced q11EdgeS004G039082P08AtanRatio q11EdgeS004G039082P08AtanIndex q11EdgeS004G039082P08AtanSeries q11EdgeS004G039082P08AtanShifted
    q11EdgeS004G039082P08AtanIndex_exact q11EdgeS004G039082P08AtanRatio_exact q11EdgeS004G039082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P08AtanSeries.lo = N3.frac (1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e01866e96e9423c7
  have hBridge9 : q11EdgeS004G039082P08AtanSeries.hi = N3.frac (1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b532f7bbcd40c4a4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1943951893590163243504038708810189203729958702519528214686926420642892911677337438318522914760573620920526386663393371380916282191077875020744885036501049597 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G039082P08AtanSeries.lo) = N3.frac (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1943951893607775105687821465334580844680570330244952012109926864337328918459688379433547106213568874300767229381543434343161503855961654151686775591595007747 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G039082P08AtanSeries.hi) = N3.frac (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P08AtanShifted.lo = N3.frac (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e1e6ab6187e6c4c
  have hBridge21 : q11EdgeS004G039082P08AtanShifted.hi = N3.frac (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f17d4877dcdf7c90
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G039082P08AtanSeries.lo) = q11EdgeS004G039082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G039082P08AtanSeries.hi) = q11EdgeS004G039082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_94639978bdff9d23 : q11EdgeS004G039082P08AtanPositive.lo = N3.frac (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd2069081b1ff11f : q11EdgeS004G039082P08AtanPositive.hi = N3.frac (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G039082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P08AtanPositive_exact : atanP q11EdgeS004G039082P08AtanMagnitude = q11EdgeS004G039082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P08AtanMagnitude q11EdgeS004G039082P08AtanReduced q11EdgeS004G039082P08AtanShifted q11EdgeS004G039082P08AtanPositive
    q11EdgeS004G039082P08AtanReduced_exact q11EdgeS004G039082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P08AtanMagnitude = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hInt5 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (2738466317754280356311 : Int) * 1 ≤ (1 : Int) * 7549435935350000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4810969617595719643689 rfl
  have hBridge8 : q11EdgeS004G039082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P08AtanShifted.lo = N3.frac (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8e1e6ab6187e6c4c
  have hBridge10 : q11EdgeS004G039082P08AtanShifted.hi = N3.frac (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f17d4877dcdf7c90
  have hBridge11 : q11EdgeS004G039082P08AtanPositive.lo = N3.frac (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94639978bdff9d23
  have hBridge12 : q11EdgeS004G039082P08AtanPositive.hi = N3.frac (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd2069081b1ff11f
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G039082P08AtanShifted.lo = q11EdgeS004G039082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G039082P08AtanShifted.hi = q11EdgeS004G039082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G039082P08AtanValue_exact : atanI q11EdgeS004G039082P08AtanArgument = q11EdgeS004G039082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P08AtanArgument q11EdgeS004G039082P08AtanMagnitude q11EdgeS004G039082P08AtanPositive q11EdgeS004G039082P08AtanValue
    q11EdgeS004G039082P08AtanMagnitude_exact q11EdgeS004G039082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P08AtanArgument = N3.frac (2738466317754280356311) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (2738466317754280356311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2738466317754280356311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P08AtanPositive.lo = N3.frac (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94639978bdff9d23
  have hBridge10 : q11EdgeS004G039082P08AtanPositive.hi = N3.frac (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd2069081b1ff11f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (382604994553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1780002967357968758700961970249172113726882968939838901505776896346957949267520514566335992493045612232699037608668373026471826776009278228490143853359893812997453326057472 rfl
  have hInt13 : (626332991123024293110993114107621145253464412448060049089353957685702076183312800750410897855164059440822810033741375842268224963823378837086183383531339766437929841970797 : Int) * 1099511627776 < ((382604994553 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19922324789024778100113834116052542176420753765359504771992386806000386414224667620149619186890334530749335029587771976093985249252044160269420664016106187002546673942527 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P08AtanPositive.lo) = N3.frac (382604994553) 1099511627776 := root129_rdn_cert (382604994553 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((382604994556 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26889987144278031318325718686981052432827279831795341299357814549105484410154554405646785885732855482513155892670236305912028529750663873715864550926576748975408518529023 rfl
  have hInt17 : (626332991124703891177468975255230680360839187855678113359256157982220643198347791556232518820064237024838500785123066179307582576493745185446826725863985800459528560849299 : Int) * 1099511627776 ≤ (382604994556 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1773035305002715505482750085678243603470476442873403064978411468603852851271590627780838825794203091280935216745585908696653783495510658515043699966449423251024591481470976 rfl
  have hBridge18 : (rup q11EdgeS004G039082P08AtanPositive.hi) = N3.frac (382604994556) 1099511627776 := root129_rup_cert (382604994556 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P08AtanValue.lo = N3.frac (382604994553) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082P08AtanValue.hi = N3.frac (95651248639) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (382604994553 : Int) * 1099511627776 = (382604994553 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P08AtanPositive.lo) = q11EdgeS004G039082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (382604994556 : Int) * 274877906944 = (95651248639 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P08AtanPositive.hi) = q11EdgeS004G039082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P08 : EV := ⟨⟨((15146690495 : Rat) / 549755813888), ((30293380995 : Rat) / 1099511627776)⟩, ⟨((62048880251 : Rat) / 549755813888), ((15512220063 : Rat) / 137438953472)⟩, ⟨((382604994553 : Rat) / 1099511627776), ((95651248639 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G039082P08AtU_exact : edge q11EdgeS004G039082P08U q11EdgeS004G039082Y = q11EdgeS004G039082P08 := by
  refine q11Edge082_exact q11EdgeS004G039082P08U q11EdgeS004G039082Y q11EdgeS004G039082P08LogArgument q11EdgeS004G039082P08AtanArgument q11EdgeS004G039082P08LogValue q11EdgeS004G039082P08AtanValue q11EdgeS004G039082P08
    q11EdgeS004G039082P08LogArgument_exact q11EdgeS004G039082P08AtanArgument_exact q11EdgeS004G039082P08LogValue_exact q11EdgeS004G039082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P08U = N3.frac (2738466317754280356311) (7173642109874103445000) := rfl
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
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (2738466317754280356311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2738466317754280356311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P08LogValue.lo = N3.frac (62048880251) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G039082P08LogValue.hi = N3.frac (15512220063) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (62048880251 : Int) * (549755813888 : Int) = (62048880251 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.lo) = N3.frac (62048880251) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (15512220063 : Int) * (137438953472 : Int) = (15512220063 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.hi) = N3.frac (15512220063) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P08AtanValue.lo = N3.frac (382604994553) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082P08AtanValue.hi = N3.frac (95651248639) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((62048880251 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-487706933637 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.lo) - (1 : Rat)) = N3.frac (-487706933637) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2738466317754280356311 : Int) * (-487706933637 : Int) * (3943751456655067260620279644160000 : Int) = (-1335569010700146564608061591133107 : Int) * 7173642109874103445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1335569010700146564608061591133107) (3943751456655067260620279644160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (382604994553 : Int) * (12324223302047085189438373888 : Int) = (4513206085816889390857109375 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P08AtanValue.lo) = N3.frac (4513206085816889390857109375) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3943751456655067260620279644160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1335569010700146564608061591133107 : Int) * 12324223302047085189438373888 + (4513206085816889390857109375 : Int) * 3943751456655067260620279644160000) * (3943751456655067260620279644160000 : Int) = (108656936761258040466213408866893 : Int) * 3943751456655067260620279644160000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P08AtanValue.lo)) = N3.frac (108656936761258040466213408866893) (3943751456655067260620279644160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((15512220063 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-121926733409 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.hi) - (1 : Rat)) = N3.frac (-121926733409) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2738466317754280356311 : Int) * (-121926733409 : Int) * (985937864163766815155069911040000 : Int) = (-333892252674352024572576827694199 : Int) * 7173642109874103445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.hi) - (1 : Rat))) = N3.frac (-333892252674352024572576827694199) (985937864163766815155069911040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (95651248639 : Int) * (3081055825511771297359593472 : Int) = (1128301521463069342951015625 : Int) * 1434728421974820689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P08AtanValue.hi) = N3.frac (1128301521463069342951015625) (3081055825511771297359593472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-333892252674352024572576827694199 : Int) * 3081055825511771297359593472 + (1128301521463069342951015625 : Int) * 985937864163766815155069911040000) * (985937864163766815155069911040000 : Int) = (27164234193830165171748172305801 : Int) * 985937864163766815155069911040000 * 3081055825511771297359593472 := rfl
  have hBridge77 : ((q11EdgeS004G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P08AtanValue.hi)) = N3.frac (27164234193830165171748172305801) (985937864163766815155069911040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3943751456655067260620279644160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (30293380990 : Int) * 3943751456655067260620279644160000 ≤ (108656936761258040466213408866893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1205298026528628133354845627219968 rfl
  have hInt80 : (108656936761258040466213408866893 : Int) * 1099511627776 < ((30293380990 : Int)+1) * 3943751456655067260620279644160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2738453430126439127265434016940031 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P08AtanValue.lo))) = N3.frac (30293380990) 1099511627776 := root129_rdn_cert (30293380990 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (985937864163766815155069911040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((30293380995 : Int)-1) * 985937864163766815155069911040000 < (27164234193830165171748172305801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223076662413269533663773983768575 rfl
  have hInt84 : (27164234193830165171748172305801 : Int) * 1099511627776 ≤ (30293380995 : Int) * 985937864163766815155069911040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 762861201750497281491295927271424 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P08AtanValue.hi))) = N3.frac (30293380995) 1099511627776 := root129_rup_cert (30293380995 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P08.g.lo = N3.frac (15146690495) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (30293380990 : Int) * 549755813888 = (15146690495 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P08AtanValue.lo))) = q11EdgeS004G039082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P08.g.hi = N3.frac (30293380995) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30293380995 : Int) * 1099511627776 = (30293380995 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P08AtanValue.hi))) = q11EdgeS004G039082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P08.l.lo = N3.frac (62048880251) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (62048880251 : Int) * 549755813888 = (62048880251 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.lo) = q11EdgeS004G039082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P08.l.hi = N3.frac (15512220063) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (15512220063 : Int) * 137438953472 = (15512220063 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P08LogValue.hi) = q11EdgeS004G039082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P08.a.lo = N3.frac (382604994553) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (382604994553 : Int) * 1099511627776 = (382604994553 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082P08AtanValue.lo = q11EdgeS004G039082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P08.a.hi = N3.frac (95651248639) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (95651248639 : Int) * 274877906944 = (95651248639 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G039082P08AtanValue.hi = q11EdgeS004G039082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P08_exact : edge (q11EdgeS004G039082X - pinnedEdge 8) q11EdgeS004G039082Y = q11EdgeS004G039082P08 := by
  rw [q11EdgeS004G039082P08U_exact]
  exact q11EdgeS004G039082P08AtU_exact

end Li2Lean.P0.Q11Data
end
