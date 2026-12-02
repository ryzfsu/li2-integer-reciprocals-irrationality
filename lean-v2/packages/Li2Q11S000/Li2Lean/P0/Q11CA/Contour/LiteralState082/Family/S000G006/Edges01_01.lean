/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082P01U : Rat := ((5078467365383871553967 : Rat) / 2500062137502148602500)
def q11EdgeS000G006082P01LogArgument : Rat := ((25791645419456545259419473943855039393437089 : Rat) / 6250310691371812185767580303992703006250000)
def q11EdgeS000G006082P01AtanArgument : Rat := ((5078467365383871553967 : Rat) / 28541867275000000000)
theorem q11EdgeS000G006082P01U_exact : q11EdgeS000G006082X - pinnedEdge 1 = q11EdgeS000G006082P01U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (12 : Int) * 5000124275004297205000) * (2500062137502148602500 : Int) = (5078467365383871553967 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 1) = N3.frac (5078467365383871553967) (2500062137502148602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P01U = N3.frac (5078467365383871553967) (2500062137502148602500) := rfl
  have hInt9 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5078467365383871553967 : Int) * 2500062137502148602500 = (5078467365383871553967 : Int) * 2500062137502148602500 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 1) = q11EdgeS000G006082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P01LogArgument_exact : q11EdgeS000G006082P01U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P01LogArgument := by
  have hBridge1 : q11EdgeS000G006082P01U = N3.frac (5078467365383871553967) (2500062137502148602500) := rfl
  have hInt2 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5078467365383871553967 : Int) * (5078467365383871553967 : Int) * (6250310691371812185767580303992703006250000 : Int) = (25790830781269001543493848943855039393437089 : Int) * 2500062137502148602500 * 2500062137502148602500 := rfl
  have hBridge6 : (q11EdgeS000G006082P01U * q11EdgeS000G006082P01U) = N3.frac (25790830781269001543493848943855039393437089) (6250310691371812185767580303992703006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01U ^ 2) = (q11EdgeS000G006082P01U * q11EdgeS000G006082P01U) := pow_two q11EdgeS000G006082P01U
  have hBridge8 : (q11EdgeS000G006082P01U ^ 2) = N3.frac (25790830781269001543493848943855039393437089) (6250310691371812185767580303992703006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25790830781269001543493848943855039393437089 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 6250310691371812185767580303992703006250000) * (6250310691371812185767580303992703006250000 : Int) = (25791645419456545259419473943855039393437089 : Int) * 6250310691371812185767580303992703006250000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P01U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (25791645419456545259419473943855039393437089) (6250310691371812185767580303992703006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P01LogArgument = N3.frac (25791645419456545259419473943855039393437089) (6250310691371812185767580303992703006250000) := rfl
  have hInt23 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25791645419456545259419473943855039393437089 : Int) * 6250310691371812185767580303992703006250000 = (25791645419456545259419473943855039393437089 : Int) * 6250310691371812185767580303992703006250000 := rfl
  have hBridge26 : ((q11EdgeS000G006082P01U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P01AtanArgument_exact : q11EdgeS000G006082P01U / q11EdgeS000G006082Y = q11EdgeS000G006082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P01U = N3.frac (5078467365383871553967) (2500062137502148602500) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5078467365383871553967 : Int) * 1000024855000859441 * (28541867275000000000 : Int) = (5078467365383871553967 : Int) * 2500062137502148602500 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P01U / q11EdgeS000G006082Y) = N3.frac (5078467365383871553967) (28541867275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P01AtanArgument = N3.frac (5078467365383871553967) (28541867275000000000) := rfl
  have hInt10 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5078467365383871553967 : Int) * 28541867275000000000 = (5078467365383871553967 : Int) * 28541867275000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P01U / q11EdgeS000G006082Y) = q11EdgeS000G006082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P01LogK : Int := 2
def q11EdgeS000G006082P01LogDown : Rat := ((567136088077 : Rat) / 549755813888)
def q11EdgeS000G006082P01LogUp : Rat := ((1134272176155 : Rat) / 1099511627776)
def q11EdgeS000G006082P01LogY : Rat := ((17380274189 : Rat) / 1116891901965)
theorem q11EdgeS000G006082P01LogK_exact : logRed q11EdgeS000G006082P01LogArgument = q11EdgeS000G006082P01LogK := by
  have hBridge1 : q11EdgeS000G006082P01LogArgument = N3.frac (25791645419456545259419473943855039393437089) (6250310691371812185767580303992703006250000) := rfl
  have hInt2 : (6250310691371812185767580303992703006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2926335713753989456015556599853775043194191 : Int) * 25791645419456545259419473943855039393437089 + (12075401821484493081583078221971232852011483 : Int) * 6250310691371812185767580303992703006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P01LogArgument.num = (25791645419456545259419473943855039393437089 : Int) ∧ q11EdgeS000G006082P01LogArgument.den = (6250310691371812185767580303992703006250000 : Nat) := N3.canonical hInt2 (-2926335713753989456015556599853775043194191) (12075401821484493081583078221971232852011483) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25791645419456545259419473943855039393437089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25791645419456545259419473943855039393437089 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25791645419456545259419473943855039393437089 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250310691371812185767580303992703006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250310691371812185767580303992703006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250310691371812185767580303992703006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25791645419456545259419473943855039393437089 : Int) * 1 * (25001242765487248743070321215970812025000000 : Int) = (25791645419456545259419473943855039393437089 : Int) * 6250310691371812185767580303992703006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P01LogArgument / pow2z (2 : Int)) = N3.frac (25791645419456545259419473943855039393437089) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25791645419456545259419473943855039393437089 : Int) * 3 ≤ (4 : Int) * 25001242765487248743070321215970812025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22630034803579359194022863032318129919688733 rfl
  have hBridge42 : (q11EdgeS000G006082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt45 : (2 : Int) * 25001242765487248743070321215970812025000000 ≤ (25791645419456545259419473943855039393437089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27372450727395138292117779399623494130311267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25791645419456545259419473943855039393437089 : Int) - (Nat.log2 6250310691371812185767580303992703006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G006082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G006082P01LogDown_exact : rdn (q11EdgeS000G006082P01LogArgument / pow2z q11EdgeS000G006082P01LogK) = q11EdgeS000G006082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogArgument = N3.frac (25791645419456545259419473943855039393437089) (6250310691371812185767580303992703006250000) := rfl
  have hInt10 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25791645419456545259419473943855039393437089 : Int) * 1 * (25001242765487248743070321215970812025000000 : Int) = (25791645419456545259419473943855039393437089 : Int) * 6250310691371812185767580303992703006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P01LogArgument / pow2z q11EdgeS000G006082P01LogK) = N3.frac (25791645419456545259419473943855039393437089) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25001242765487248743070321215970812025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134272176154 : Int) * 25001242765487248743070321215970812025000000 ≤ (25791645419456545259419473943855039393437089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4409661541047519710664420715395965990984064 rfl
  have hInt18 : (25791645419456545259419473943855039393437089 : Int) * 1099511627776 < ((1134272176154 : Int)+1) * 25001242765487248743070321215970812025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20591581224439729032405900500574846034015935 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P01LogArgument / pow2z q11EdgeS000G006082P01LogK)) = N3.frac (1134272176154) 1099511627776 := root129_rdn_cert (1134272176154 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P01LogDown = N3.frac (567136088077) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134272176154 : Int) * 549755813888 = (567136088077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P01LogArgument / pow2z q11EdgeS000G006082P01LogK)) = q11EdgeS000G006082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P01LogUp_exact : rup (q11EdgeS000G006082P01LogArgument / pow2z q11EdgeS000G006082P01LogK) = q11EdgeS000G006082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogArgument = N3.frac (25791645419456545259419473943855039393437089) (6250310691371812185767580303992703006250000) := rfl
  have hInt10 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25791645419456545259419473943855039393437089 : Int) * 1 * (25001242765487248743070321215970812025000000 : Int) = (25791645419456545259419473943855039393437089 : Int) * 6250310691371812185767580303992703006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P01LogArgument / pow2z q11EdgeS000G006082P01LogK) = N3.frac (25791645419456545259419473943855039393437089) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25001242765487248743070321215970812025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134272176155 : Int)-1) * 25001242765487248743070321215970812025000000 < (25791645419456545259419473943855039393437089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4409661541047519710664420715395965990984063 rfl
  have hInt18 : (25791645419456545259419473943855039393437089 : Int) * 1099511627776 ≤ (1134272176155 : Int) * 25001242765487248743070321215970812025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20591581224439729032405900500574846034015936 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P01LogArgument / pow2z q11EdgeS000G006082P01LogK)) = N3.frac (1134272176155) 1099511627776 := root129_rup_cert (1134272176155 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P01LogUp = N3.frac (1134272176155) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134272176155 : Int) * 1099511627776 = (1134272176155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P01LogArgument / pow2z q11EdgeS000G006082P01LogK)) = q11EdgeS000G006082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P01LogY_exact : logCoordinate q11EdgeS000G006082P01LogDown = q11EdgeS000G006082P01LogY := by
  have hBridge1 : q11EdgeS000G006082P01LogDown = N3.frac (567136088077) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((567136088077 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17380274189 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P01LogDown - (1 : Rat)) = N3.frac (17380274189) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((567136088077 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116891901965 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P01LogDown + (1 : Rat)) = N3.frac (1116891901965) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17380274189 : Int) * 549755813888 * (1116891901965 : Int) = (17380274189 : Int) * 549755813888 * (1116891901965 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P01LogDown - (1 : Rat)) / (q11EdgeS000G006082P01LogDown + (1 : Rat))) = N3.frac (17380274189) (1116891901965) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P01LogDown = ((q11EdgeS000G006082P01LogDown - (1 : Rat)) / (q11EdgeS000G006082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P01LogDown = N3.frac (17380274189) (1116891901965) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt23 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17380274189 : Int) * 1116891901965 = (17380274189 : Int) * 1116891901965 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P01LogDown = q11EdgeS000G006082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P01LogH0 : Rat := ((11076891720161287919153706152733770505838666045237720686467742435785637503511477759543624970280506097639944492658396241292 : Rat) / 11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625)
def q11EdgeS000G006082P01LogH1 : Rat := ((2960072978305611630543957930119007429691423521151097015594852338265972598294103372627875871538227 : Rat) / 8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625)
def q11EdgeS000G006082P01LogH2 : Rat := ((1423781694306673407708911859589951023143636474554409077587385949953839712 : Rat) / 7117677117281113367761144432873612994888170497377917163437672439736140625)
def q11EdgeS000G006082P01LogH3 : Rat := ((815266811437087922149582400842878691996405564747 : Rat) / 5705792828406705848957884625536572548130097835625)
def q11EdgeS000G006082P01LogH4 : Rat := ((508320051585292972442332 : Rat) / 4573974242474982293157825)
def q11EdgeS000G006082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P01LogP1 : Rat := ((302073930884819607721 : Rat) / 1247447520674995170861225)
def q11EdgeS000G006082P01LogP2 : Rat := ((91248659720206773273587365267544322813841 : Rat) / 1556125316838192504261241261509974331308208500625)
def q11EdgeS000G006082P01LogP3 : Rat := ((27563841329654163714071871369655374588016117190253384529266361 : Rat) / 1941184668349394554843948481692803544060410135648522862755728847200765625)
def q11EdgeS000G006082P01LogP4 : Rat := ((8326317900734086046561570669165667380322998948928130360462254107846761783941173281 : Rat) / 2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625)
def q11EdgeS000G006082P01LogP5 : Rat := ((2515163578071384595730890872659671667011758243707151269802033333982077177781313691449627429834906502601 : Rat) / 3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625)
def q11EdgeS000G006082P01LogP6 : Rat := ((759765348846351015877160704035365606192483217228519018665040034535610770557897414628205112358535232721362715354128886182321 : Rat) / 3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625)
theorem q11EdgeS000G006082P01LogH6_exact : hsum (q11EdgeS000G006082P01LogY ^ 2) 6 0 = q11EdgeS000G006082P01LogH6 := by
  have hBridge1 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt2 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge6 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge8 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P01LogH5_exact : hsum (q11EdgeS000G006082P01LogY ^ 2) 5 1 = q11EdgeS000G006082P01LogH5 := by
  have hBridge1 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt2 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge6 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge8 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302073930884819607721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247447520674995170861225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH6)) = q11EdgeS000G006082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 5 0 q11EdgeS000G006082P01LogH6 q11EdgeS000G006082P01LogH5 q11EdgeS000G006082P01LogH6_exact hBridge32
theorem q11EdgeS000G006082P01LogH4_exact : hsum (q11EdgeS000G006082P01LogY ^ 2) 4 2 = q11EdgeS000G006082P01LogH4 := by
  have hBridge1 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt2 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge6 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge8 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogH4 = N3.frac (508320051585292972442332) (4573974242474982293157825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13721922727424946879473475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302073930884819607721 : Int) * (1 : Int) * (13721922727424946879473475 : Int) = (302073930884819607721 : Int) * 1247447520674995170861225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH5) = N3.frac (302073930884819607721) (13721922727424946879473475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13721922727424946879473475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4573974242474982293157825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13721922727424946879473475 + (302073930884819607721 : Int) * 9) * (4573974242474982293157825 : Int) = (508320051585292972442332 : Int) * 9 * 13721922727424946879473475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH5)) = N3.frac (508320051585292972442332) (4573974242474982293157825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4573974242474982293157825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4573974242474982293157825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (508320051585292972442332 : Int) * 4573974242474982293157825 = (508320051585292972442332 : Int) * 4573974242474982293157825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH5)) = q11EdgeS000G006082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 4 1 q11EdgeS000G006082P01LogH5 q11EdgeS000G006082P01LogH4 q11EdgeS000G006082P01LogH5_exact hBridge32
theorem q11EdgeS000G006082P01LogH3_exact : hsum (q11EdgeS000G006082P01LogY ^ 2) 3 3 = q11EdgeS000G006082P01LogH3 := by
  have hBridge1 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt2 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge6 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge8 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogH3 = N3.frac (815266811437087922149582400842878691996405564747) (5705792828406705848957884625536572548130097835625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P01LogH4 = N3.frac (508320051585292972442332) (4573974242474982293157825) := rfl
  have hInt19 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4573974242474982293157825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5705792828406705848957884625536572548130097835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302073930884819607721 : Int) * (508320051585292972442332 : Int) * (5705792828406705848957884625536572548130097835625 : Int) = (153550236129943727027454337654042263534445372 : Int) * 1247447520674995170861225 * 4573974242474982293157825 := rfl
  have hBridge23 : ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH4) = N3.frac (153550236129943727027454337654042263534445372) (5705792828406705848957884625536572548130097835625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5705792828406705848957884625536572548130097835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5705792828406705848957884625536572548130097835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5705792828406705848957884625536572548130097835625 + (153550236129943727027454337654042263534445372 : Int) * 7) * (5705792828406705848957884625536572548130097835625 : Int) = (815266811437087922149582400842878691996405564747 : Int) * 7 * 5705792828406705848957884625536572548130097835625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH4)) = N3.frac (815266811437087922149582400842878691996405564747) (5705792828406705848957884625536572548130097835625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5705792828406705848957884625536572548130097835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5705792828406705848957884625536572548130097835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (815266811437087922149582400842878691996405564747 : Int) * 5705792828406705848957884625536572548130097835625 = (815266811437087922149582400842878691996405564747 : Int) * 5705792828406705848957884625536572548130097835625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH4)) = q11EdgeS000G006082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 3 2 q11EdgeS000G006082P01LogH4 q11EdgeS000G006082P01LogH3 q11EdgeS000G006082P01LogH4_exact hBridge32
theorem q11EdgeS000G006082P01LogH2_exact : hsum (q11EdgeS000G006082P01LogY ^ 2) 2 4 = q11EdgeS000G006082P01LogH2 := by
  have hBridge1 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt2 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge6 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge8 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogH2 = N3.frac (1423781694306673407708911859589951023143636474554409077587385949953839712) (7117677117281113367761144432873612994888170497377917163437672439736140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P01LogH3 = N3.frac (815266811437087922149582400842878691996405564747) (5705792828406705848957884625536572548130097835625) := rfl
  have hInt19 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5705792828406705848957884625536572548130097835625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7117677117281113367761144432873612994888170497377917163437672439736140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302073930884819607721 : Int) * (815266811437087922149582400842878691996405564747 : Int) * (7117677117281113367761144432873612994888170497377917163437672439736140625 : Int) = (246270850450734156682973015228424166002375078825644899851462006611587 : Int) * 1247447520674995170861225 * 5705792828406705848957884625536572548130097835625 := rfl
  have hBridge23 : ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH3) = N3.frac (246270850450734156682973015228424166002375078825644899851462006611587) (7117677117281113367761144432873612994888170497377917163437672439736140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7117677117281113367761144432873612994888170497377917163437672439736140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7117677117281113367761144432873612994888170497377917163437672439736140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7117677117281113367761144432873612994888170497377917163437672439736140625 + (246270850450734156682973015228424166002375078825644899851462006611587 : Int) * 5) * (7117677117281113367761144432873612994888170497377917163437672439736140625 : Int) = (1423781694306673407708911859589951023143636474554409077587385949953839712 : Int) * 5 * 7117677117281113367761144432873612994888170497377917163437672439736140625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH3)) = N3.frac (1423781694306673407708911859589951023143636474554409077587385949953839712) (7117677117281113367761144432873612994888170497377917163437672439736140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7117677117281113367761144432873612994888170497377917163437672439736140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7117677117281113367761144432873612994888170497377917163437672439736140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1423781694306673407708911859589951023143636474554409077587385949953839712 : Int) * 7117677117281113367761144432873612994888170497377917163437672439736140625 = (1423781694306673407708911859589951023143636474554409077587385949953839712 : Int) * 7117677117281113367761144432873612994888170497377917163437672439736140625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH3)) = q11EdgeS000G006082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 2 3 q11EdgeS000G006082P01LogH3 q11EdgeS000G006082P01LogH2 q11EdgeS000G006082P01LogH3_exact hBridge32
theorem q11EdgeS000G006082P01LogH1_exact : hsum (q11EdgeS000G006082P01LogY ^ 2) 1 5 = q11EdgeS000G006082P01LogH1 := by
  have hBridge1 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt2 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge6 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge8 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogH1 = N3.frac (2960072978305611630543957930119007429691423521151097015594852338265972598294103372627875871538227) (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P01LogH2 = N3.frac (1423781694306673407708911859589951023143636474554409077587385949953839712) (7117677117281113367761144432873612994888170497377917163437672439736140625) := rfl
  have hInt19 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7117677117281113367761144432873612994888170497377917163437672439736140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302073930884819607721 : Int) * (1423781694306673407708911859589951023143636474554409077587385949953839712 : Int) * (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 : Int) = (430087333121065421729894805131406383026664320571550366547156230631171969729891552029551616352 : Int) * 1247447520674995170861225 * 7117677117281113367761144432873612994888170497377917163437672439736140625 := rfl
  have hBridge23 : ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH2) = N3.frac (430087333121065421729894805131406383026664320571550366547156230631171969729891552029551616352) (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 + (430087333121065421729894805131406383026664320571550366547156230631171969729891552029551616352 : Int) * 3) * (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 : Int) = (2960072978305611630543957930119007429691423521151097015594852338265972598294103372627875871538227 : Int) * 3 * 8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH2)) = N3.frac (2960072978305611630543957930119007429691423521151097015594852338265972598294103372627875871538227) (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2960072978305611630543957930119007429691423521151097015594852338265972598294103372627875871538227 : Int) * 8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 = (2960072978305611630543957930119007429691423521151097015594852338265972598294103372627875871538227 : Int) * 8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH2)) = q11EdgeS000G006082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 1 4 q11EdgeS000G006082P01LogH2 q11EdgeS000G006082P01LogH1 q11EdgeS000G006082P01LogH2_exact hBridge32
theorem q11EdgeS000G006082P01LogH0_exact : hsum (q11EdgeS000G006082P01LogY ^ 2) 0 6 = q11EdgeS000G006082P01LogH0 := by
  have hBridge1 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt2 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge6 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge8 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P01LogH0 = N3.frac (11076891720161287919153706152733770505838666045237720686467742435785637503511477759543624970280506097639944492658396241292) (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P01LogH1 = N3.frac (2960072978305611630543957930119007429691423521151097015594852338265972598294103372627875871538227) (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625) := rfl
  have hInt19 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302073930884819607721 : Int) * (2960072978305611630543957930119007429691423521151097015594852338265972598294103372627875871538227 : Int) * (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 : Int) = (894160880262711457782024835896593979560714275113999847374994541297142793450428573381080552023747592686045002995850667 : Int) * 1247447520674995170861225 * 8878928672917471695366684105941628069925190570491576395684915546106024278973120443227538959765625 := rfl
  have hBridge23 : ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH1) = N3.frac (894160880262711457782024835896593979560714275113999847374994541297142793450428573381080552023747592686045002995850667) (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 + (894160880262711457782024835896593979560714275113999847374994541297142793450428573381080552023747592686045002995850667 : Int) * 1) * (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 : Int) = (11076891720161287919153706152733770505838666045237720686467742435785637503511477759543624970280506097639944492658396241292 : Int) * 1 * 11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH1)) = N3.frac (11076891720161287919153706152733770505838666045237720686467742435785637503511477759543624970280506097639944492658396241292) (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11076891720161287919153706152733770505838666045237720686467742435785637503511477759543624970280506097639944492658396241292 : Int) * 11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 = (11076891720161287919153706152733770505838666045237720686467742435785637503511477759543624970280506097639944492658396241292 : Int) * 11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P01LogY ^ 2) * q11EdgeS000G006082P01LogH1)) = q11EdgeS000G006082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 0 5 q11EdgeS000G006082P01LogH1 q11EdgeS000G006082P01LogH0 q11EdgeS000G006082P01LogH1_exact hBridge32
theorem q11EdgeS000G006082P01LogP0_exact : (q11EdgeS000G006082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P01LogP0 := by
  have hBridge1 : q11EdgeS000G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P01LogP1_exact : (q11EdgeS000G006082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P01LogP1 := by
  have hBridge1 : q11EdgeS000G006082P01LogP1 = N3.frac (302073930884819607721) (1247447520674995170861225) := rfl
  have hBridge2 : q11EdgeS000G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt4 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge8 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge10 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (302073930884819607721 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1 * 1247447520674995170861225 := rfl
  have hBridge15 : (q11EdgeS000G006082P01LogP0 * (q11EdgeS000G006082P01LogY ^ 2)) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302073930884819607721 : Int) * 1247447520674995170861225 = (302073930884819607721 : Int) * 1247447520674995170861225 := rfl
  have hBridge19 : (q11EdgeS000G006082P01LogP0 * (q11EdgeS000G006082P01LogY ^ 2)) = q11EdgeS000G006082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 0 q11EdgeS000G006082P01LogP0 q11EdgeS000G006082P01LogP1 q11EdgeS000G006082P01LogP0_exact hBridge19
theorem q11EdgeS000G006082P01LogP2_exact : (q11EdgeS000G006082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P01LogP2 := by
  have hBridge1 : q11EdgeS000G006082P01LogP2 = N3.frac (91248659720206773273587365267544322813841) (1556125316838192504261241261509974331308208500625) := rfl
  have hBridge2 : q11EdgeS000G006082P01LogP1 = N3.frac (302073930884819607721) (1247447520674995170861225) := rfl
  have hBridge3 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt4 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge8 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge10 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge9.trans hBridge8
  have hInt11 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1556125316838192504261241261509974331308208500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302073930884819607721 : Int) * (302073930884819607721 : Int) * (1556125316838192504261241261509974331308208500625 : Int) = (91248659720206773273587365267544322813841 : Int) * 1247447520674995170861225 * 1247447520674995170861225 := rfl
  have hBridge15 : (q11EdgeS000G006082P01LogP1 * (q11EdgeS000G006082P01LogY ^ 2)) = N3.frac (91248659720206773273587365267544322813841) (1556125316838192504261241261509974331308208500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1556125316838192504261241261509974331308208500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1556125316838192504261241261509974331308208500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91248659720206773273587365267544322813841 : Int) * 1556125316838192504261241261509974331308208500625 = (91248659720206773273587365267544322813841 : Int) * 1556125316838192504261241261509974331308208500625 := rfl
  have hBridge19 : (q11EdgeS000G006082P01LogP1 * (q11EdgeS000G006082P01LogY ^ 2)) = q11EdgeS000G006082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 1 q11EdgeS000G006082P01LogP1 q11EdgeS000G006082P01LogP2 q11EdgeS000G006082P01LogP1_exact hBridge19
theorem q11EdgeS000G006082P01LogP3_exact : (q11EdgeS000G006082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P01LogP3 := by
  have hBridge1 : q11EdgeS000G006082P01LogP3 = N3.frac (27563841329654163714071871369655374588016117190253384529266361) (1941184668349394554843948481692803544060410135648522862755728847200765625) := rfl
  have hBridge2 : q11EdgeS000G006082P01LogP2 = N3.frac (91248659720206773273587365267544322813841) (1556125316838192504261241261509974331308208500625) := rfl
  have hBridge3 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt4 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge8 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge10 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge9.trans hBridge8
  have hInt11 : (1556125316838192504261241261509974331308208500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1941184668349394554843948481692803544060410135648522862755728847200765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91248659720206773273587365267544322813841 : Int) * (302073930884819607721 : Int) * (1941184668349394554843948481692803544060410135648522862755728847200765625 : Int) = (27563841329654163714071871369655374588016117190253384529266361 : Int) * 1556125316838192504261241261509974331308208500625 * 1247447520674995170861225 := rfl
  have hBridge15 : (q11EdgeS000G006082P01LogP2 * (q11EdgeS000G006082P01LogY ^ 2)) = N3.frac (27563841329654163714071871369655374588016117190253384529266361) (1941184668349394554843948481692803544060410135648522862755728847200765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1941184668349394554843948481692803544060410135648522862755728847200765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1941184668349394554843948481692803544060410135648522862755728847200765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27563841329654163714071871369655374588016117190253384529266361 : Int) * 1941184668349394554843948481692803544060410135648522862755728847200765625 = (27563841329654163714071871369655374588016117190253384529266361 : Int) * 1941184668349394554843948481692803544060410135648522862755728847200765625 := rfl
  have hBridge19 : (q11EdgeS000G006082P01LogP2 * (q11EdgeS000G006082P01LogY ^ 2)) = q11EdgeS000G006082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 2 q11EdgeS000G006082P01LogP2 q11EdgeS000G006082P01LogP3 q11EdgeS000G006082P01LogP2_exact hBridge19
theorem q11EdgeS000G006082P01LogP4_exact : (q11EdgeS000G006082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P01LogP4 := by
  have hBridge1 : q11EdgeS000G006082P01LogP4 = N3.frac (8326317900734086046561570669165667380322998948928130360462254107846761783941173281) (2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625) := rfl
  have hBridge2 : q11EdgeS000G006082P01LogP3 = N3.frac (27563841329654163714071871369655374588016117190253384529266361) (1941184668349394554843948481692803544060410135648522862755728847200765625) := rfl
  have hBridge3 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt4 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge8 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge10 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge9.trans hBridge8
  have hInt11 : (1941184668349394554843948481692803544060410135648522862755728847200765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27563841329654163714071871369655374588016117190253384529266361 : Int) * (302073930884819607721 : Int) * (2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625 : Int) = (8326317900734086046561570669165667380322998948928130360462254107846761783941173281 : Int) * 1941184668349394554843948481692803544060410135648522862755728847200765625 * 1247447520674995170861225 := rfl
  have hBridge15 : (q11EdgeS000G006082P01LogP3 * (q11EdgeS000G006082P01LogY ^ 2)) = N3.frac (8326317900734086046561570669165667380322998948928130360462254107846761783941173281) (2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8326317900734086046561570669165667380322998948928130360462254107846761783941173281 : Int) * 2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625 = (8326317900734086046561570669165667380322998948928130360462254107846761783941173281 : Int) * 2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625 := rfl
  have hBridge19 : (q11EdgeS000G006082P01LogP3 * (q11EdgeS000G006082P01LogY ^ 2)) = q11EdgeS000G006082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 3 q11EdgeS000G006082P01LogP3 q11EdgeS000G006082P01LogP4 q11EdgeS000G006082P01LogP3_exact hBridge19
theorem q11EdgeS000G006082P01LogP5_exact : (q11EdgeS000G006082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P01LogP5 := by
  have hBridge1 : q11EdgeS000G006082P01LogP5 = N3.frac (2515163578071384595730890872659671667011758243707151269802033333982077177781313691449627429834906502601) (3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625) := rfl
  have hBridge2 : q11EdgeS000G006082P01LogP4 = N3.frac (8326317900734086046561570669165667380322998948928130360462254107846761783941173281) (2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625) := rfl
  have hBridge3 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt4 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge8 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge10 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge9.trans hBridge8
  have hInt11 : (2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8326317900734086046561570669165667380322998948928130360462254107846761783941173281 : Int) * (302073930884819607721 : Int) * (3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625 : Int) = (2515163578071384595730890872659671667011758243707151269802033333982077177781313691449627429834906502601 : Int) * 2421526001704765007827277483438625837252324701043157198823158785301642985174487393607510625390625 * 1247447520674995170861225 := rfl
  have hBridge15 : (q11EdgeS000G006082P01LogP4 * (q11EdgeS000G006082P01LogY ^ 2)) = N3.frac (2515163578071384595730890872659671667011758243707151269802033333982077177781313691449627429834906502601) (3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2515163578071384595730890872659671667011758243707151269802033333982077177781313691449627429834906502601 : Int) * 3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625 = (2515163578071384595730890872659671667011758243707151269802033333982077177781313691449627429834906502601 : Int) * 3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625 := rfl
  have hBridge19 : (q11EdgeS000G006082P01LogP4 * (q11EdgeS000G006082P01LogY ^ 2)) = q11EdgeS000G006082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 4 q11EdgeS000G006082P01LogP4 q11EdgeS000G006082P01LogP5 q11EdgeS000G006082P01LogP4_exact hBridge19
theorem q11EdgeS000G006082P01LogP6_exact : (q11EdgeS000G006082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P01LogP6 := by
  have hBridge1 : q11EdgeS000G006082P01LogP6 = N3.frac (759765348846351015877160704035365606192483217228519018665040034535610770557897414628205112358535232721362715354128886182321) (3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625) := rfl
  have hBridge2 : q11EdgeS000G006082P01LogP5 = N3.frac (2515163578071384595730890872659671667011758243707151269802033333982077177781313691449627429834906502601) (3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625) := rfl
  have hBridge3 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hInt4 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge8 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge10 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge9.trans hBridge8
  have hInt11 : (3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2515163578071384595730890872659671667011758243707151269802033333982077177781313691449627429834906502601 : Int) * (302073930884819607721 : Int) * (3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625 : Int) = (759765348846351015877160704035365606192483217228519018665040034535610770557897414628205112358535232721362715354128886182321 : Int) * 3020726607076643238462524762153965612325210544807983641805554756703001916559461999355521060835040640921979576633291015625 * 1247447520674995170861225 := rfl
  have hBridge15 : (q11EdgeS000G006082P01LogP5 * (q11EdgeS000G006082P01LogY ^ 2)) = N3.frac (759765348846351015877160704035365606192483217228519018665040034535610770557897414628205112358535232721362715354128886182321) (3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (759765348846351015877160704035365606192483217228519018665040034535610770557897414628205112358535232721362715354128886182321 : Int) * 3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625 = (759765348846351015877160704035365606192483217228519018665040034535610770557897414628205112358535232721362715354128886182321 : Int) * 3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625 := rfl
  have hBridge19 : (q11EdgeS000G006082P01LogP5 * (q11EdgeS000G006082P01LogY ^ 2)) = q11EdgeS000G006082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01LogY ^ 2) 5 q11EdgeS000G006082P01LogP5 q11EdgeS000G006082P01LogP6 q11EdgeS000G006082P01LogP5_exact hBridge19
def q11EdgeS000G006082P01LogPositive : QI := ⟨((1558469161655 : Rat) / 1099511627776), ((1558469161657 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P01LogPositive_exact : logPos q11EdgeS000G006082P01LogArgument q11EdgeS000G006082P01LogK = q11EdgeS000G006082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P01LogArgument q11EdgeS000G006082P01LogK q11EdgeS000G006082P01LogDown q11EdgeS000G006082P01LogUp q11EdgeS000G006082P01LogY q11EdgeS000G006082P01LogH0 q11EdgeS000G006082P01LogP6 q11EdgeS000G006082P01LogPositive
    q11EdgeS000G006082P01LogDown_exact q11EdgeS000G006082P01LogUp_exact q11EdgeS000G006082P01LogY_exact q11EdgeS000G006082P01LogH0_exact q11EdgeS000G006082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P01LogDown = N3.frac (567136088077) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082P01LogUp = N3.frac (1134272176155) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082P01LogY = N3.frac (17380274189) (1116891901965) := rfl
  have hBridge7 : q11EdgeS000G006082P01LogH0 = N3.frac (11076891720161287919153706152733770505838666045237720686467742435785637503511477759543624970280506097639944492658396241292) (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625) := rfl
  have hBridge8 : q11EdgeS000G006082P01LogP6 = N3.frac (759765348846351015877160704035365606192483217228519018665040034535610770557897414628205112358535232721362715354128886182321) (3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (567136088077 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567136088076 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116891901965 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116891901964 rfl
  have hInt15 : (0 : Int) * 1116891901965 ≤ (17380274189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17380274189 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G006082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17380274189 : Int) * (11076891720161287919153706152733770505838666045237720686467742435785637503511477759543624970280506097639944492658396241292 : Int) * (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 : Int) = (192519415258267043338264677770049243311277241264235863216206665437785105439190933769443613490462172218668641081143424186661963612188 : Int) * 1116891901965 * 11075997559281025207695924127897873911859105330962606686620367441244340360718027330970243889728482350047258447655400390625 := rfl
  have hBridge21 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0) = N3.frac (192519415258267043338264677770049243311277241264235863216206665437785105439190933769443613490462172218668641081143424186661963612188) (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (192519415258267043338264677770049243311277241264235863216206665437785105439190933769443613490462172218668641081143424186661963612188 : Int) * (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 : Int) = (385038830516534086676529355540098486622554482528471726432413330875570210878381867538887226980924344437337282162286848373323927224376 : Int) * 1 * 12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) = N3.frac (385038830516534086676529355540098486622554482528471726432413330875570210878381867538887226980924344437337282162286848373323927224376) (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4208669738090735244653129895016951873988992561658661078120000386692835695720500649831172208718040606207980474938223341207344636556583307531272869620361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17380274189 : Int) * (759765348846351015877160704035365606192483217228519018665040034535610770557897414628205112358535232721362715354128886182321 : Int) * (4208669738090735244653129895016951873988992561658661078120000386692835695720500649831172208718040606207980474938223341207344636556583307531272869620361328125 : Int) = (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669 : Int) * 1116891901965 * 3768197916634748930013592405442498774764578800550226691624144590583378369226388117150209038598883065909221161355547263923835657637275586181640625 := rfl
  have hBridge31 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) = N3.frac (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669) (4208669738090735244653129895016951873988992561658661078120000386692835695720500649831172208718040606207980474938223341207344636556583307531272869620361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116891901965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17380274189 : Int) * (17380274189 : Int) * (1247447520674995170861225 : Int) = (302073930884819607721 : Int) * 1116891901965 * 1116891901965 := rfl
  have hBridge36 : (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) = N3.frac (302073930884819607721) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G006082P01LogY ^ 2) = (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogY) := pow_two q11EdgeS000G006082P01LogY
  have hBridge38 : (q11EdgeS000G006082P01LogY ^ 2) = N3.frac (302073930884819607721) (1247447520674995170861225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247447520674995170861225 - (302073930884819607721 : Int) * 1) * (1247447520674995170861225 : Int) = (1247145446744110351253504 : Int) * 1 * 1247447520674995170861225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2)) = N3.frac (1247145446744110351253504) (1247447520674995170861225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4208669738090735244653129895016951873988992561658661078120000386692835695720500649831172208718040606207980474938223341207344636556583307531272869620361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247447520674995170861225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4207650593485042225269537296904938826872087783219791370805282218492148538050782470035564012277275368274755095487885747635766137093656556940663193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1247145446744110351253504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669 : Int) * 1247447520674995170861225 * (4207650593485042225269537296904938826872087783219791370805282218492148538050782470035564012277275368274755095487885747635766137093656556940663193600000000000 : Int) = (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669 : Int) * 4208669738090735244653129895016951873988992561658661078120000386692835695720500649831172208718040606207980474938223341207344636556583307531272869620361328125 * (1247145446744110351253504 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))) = N3.frac (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669) (4207650593485042225269537296904938826872087783219791370805282218492148538050782470035564012277275368274755095487885747635766137093656556940663193600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4207650593485042225269537296904938826872087783219791370805282218492148538050782470035564012277275368274755095487885747635766137093656556940663193600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669 : Int) * (2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000 : Int) = (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669 : Int) * 1 * 4207650593485042225269537296904938826872087783219791370805282218492148538050782470035564012277275368274755095487885747635766137093656556940663193600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2)))) = N3.frac (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669) (2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G006082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G006082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G006082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G006082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134272176155 : Int) * 549755813888 - (567136088077 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G006082P01LogUp - q11EdgeS000G006082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134272176154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (567136088077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1134272176154 : Int) = (1 : Int) * 1099511627776 * (567136088077 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G006082P01LogUp - q11EdgeS000G006082P01LogDown) / q11EdgeS000G006082P01LogDown) = N3.frac (1) (1134272176154) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (23142078264167732238982455132977163547796482807708852539429052201706816959279303585195602067525014525511153025183371611996713754015111063173647564800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((385038830516534086676529355540098486622554482528471726432413330875570210878381867538887226980924344437337282162286848373323927224376 : Int) * 2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000 - (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669 : Int) * 12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125) * (23142078264167732238982455132977163547796482807708852539429052201706816959279303585195602067525014525511153025183371611996713754015111063173647564800000000000 : Int) = (720299136447559039986303898387218496986237260262409079072512600567994671052620907233315799923361827822275166802692943319826993410676900965007951907927780897 : Int) * 12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 * 2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) = N3.frac (720299136447559039986303898387218496986237260262409079072512600567994671052620907233315799923361827822275166802692943319826993410676900965007951907927780897) (23142078264167732238982455132977163547796482807708852539429052201706816959279303585195602067525014525511153025183371611996713754015111063173647564800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G006082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (23142078264167732238982455132977163547796482807708852539429052201706816959279303585195602067525014525511153025183371611996713754015111063173647564800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((720299136447559039986303898387218496986237260262409079072512600567994671052620907233315799923361827822275166802692943319826993410676900965007951907927780897 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 23142078264167732238982455132977163547796482807708852539429052201706816959279303585195602067525014525511153025183371611996713754015111063173647564800000000000) * (225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 : Int) = (320332341197836647316811677473388519428052023933183456495785097500204990727162173512513905406356311169846299750594365394106023730682037372798645042408966291424698393 : Int) * 23142078264167732238982455132977163547796482807708852539429052201706816959279303585195602067525014525511153025183371611996713754015111063173647564800000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) + ((q11EdgeS000G006082P01LogK : Rat) * L2.lo)) = N3.frac (320332341197836647316811677473388519428052023933183456495785097500204990727162173512513905406356311169846299750594365394106023730682037372798645042408966291424698393) (225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((385038830516534086676529355540098486622554482528471726432413330875570210878381867538887226980924344437337282162286848373323927224376 : Int) * 2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000 + (13204930082250815488083745378950932988485554626212509214799604548890944476877825565572424345722894819114208630576320275093912424412669 : Int) * 12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125) * (4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000 : Int) = (144059827289511807997318881369805602985395020532149199919651856553954269251069299706678280140370627996943552027659769401169501200109916002212003596252971923 : Int) * 12370691980145082082158609854586190310696070922202096586513648909358551691774171718750208246818764379377215395235753537188760205078125 * 2103825296742521112634768648452469413436043891609895685402641109246074269025391235017782006138637684137377547743942873817883068546828278470331596800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) = N3.frac (144059827289511807997318881369805602985395020532149199919651856553954269251069299706678280140370627996943552027659769401169501200109916002212003596252971923) (4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134272176154 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((144059827289511807997318881369805602985395020532149199919651856553954269251069299706678280140370627996943552027659769401169501200109916002212003596252971923 : Int) * 1134272176154 + (1 : Int) * 4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000) * (4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000 : Int) = (144059827293592323900060329731644206332103833562370386756635247156837547847420356181872817593133783535883155666588783952472050370194425047429037836252971923 : Int) * 4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000 * 1134272176154 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) + ((q11EdgeS000G006082P01LogUp - q11EdgeS000G006082P01LogDown) / q11EdgeS000G006082P01LogDown)) = N3.frac (144059827293592323900060329731644206332103833562370386756635247156837547847420356181872817593133783535883155666588783952472050370194425047429037836252971923) (4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G006082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((144059827293592323900060329731644206332103833562370386756635247156837547847420356181872817593133783535883155666588783952472050370194425047429037836252971923 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000) * (225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 : Int) = (320332341198035891257830055469475804576023184263411944599361822117701189684811968220321150738005390242380790137950820525879027290161158149128046065664506338732777447 : Int) * 4628415652833546447796491026595432709559296561541770507885810440341363391855860717039120413505002905102230605036674322399342750803022212634729512960000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) + ((q11EdgeS000G006082P01LogUp - q11EdgeS000G006082P01LogDown) / q11EdgeS000G006082P01LogDown)) + ((q11EdgeS000G006082P01LogK : Rat) * L2.hi)) = N3.frac (320332341198035891257830055469475804576023184263411944599361822117701189684811968220321150738005390242380790137950820525879027290161158149128046065664506338732777447) (225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558469161655 : Int) * 225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 ≤ (320332341197836647316811677473388519428052023933183456495785097500204990727162173512513905406356311169846299750594365394106023730682037372798645042408966291424698393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200287498969040412329939705973998501120656913646659518099127119326140231307750957842811225206676378635864584423835322170399458696484208368968519381884120217281363968 rfl
  have hInt114 : (320332341197836647316811677473388519428052023933183456495785097500204990727162173512513905406356311169846299750594365394106023730682037372798645042408966291424698393 : Int) * 1099511627776 < ((1558469161655 : Int)+1) * 225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25709359079472597816373332433981611650793113772372244981234718581152903060210991231364576233997591339830269337721041228005949057569610607336632618115879782718636031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) + ((q11EdgeS000G006082P01LogK : Rat) * L2.lo))) = N3.frac (1558469161655) 1099511627776 := root129_rdn_cert (1558469161655 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558469161657 : Int)-1) * 225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 < (320332341198035891257830055469475804576023184263411944599361822117701189684811968220321150738005390242380790137950820525879027290161158149128046065664506338732777447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193361670834149527792818519588457906942209538998723526908501966837127363473163619016691325219736308365090482139122679387524170409670918839442235607546167836511567871 rfl
  have hInt118 : (320332341198035891257830055469475804576023184263411944599361822117701189684811968220321150738005390242380790137950820525879027290161158149128046065664506338732777447 : Int) * 1099511627776 ≤ (1558469161657 : Int) * 225996858048513010146313038407980112771450027419031763080361837907293134367961949074175801440673969975694853761556363398405407754053818976305152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32635187214363482353494518819522205829240488420308236171859871070165770894798330057484476220937661610604371622433684010881237344382900136862916392453832163488432128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) + ((q11EdgeS000G006082P01LogUp - q11EdgeS000G006082P01LogDown) / q11EdgeS000G006082P01LogDown)) + ((q11EdgeS000G006082P01LogK : Rat) * L2.hi))) = N3.frac (1558469161657) 1099511627776 := root129_rup_cert (1558469161657 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G006082P01LogPositive.lo = N3.frac (1558469161655) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G006082P01LogPositive.hi = N3.frac (1558469161657) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558469161655 : Int) * 1099511627776 = (1558469161655 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) + ((q11EdgeS000G006082P01LogK : Rat) * L2.lo))) = q11EdgeS000G006082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558469161657 : Int) * 1099511627776 = (1558469161657 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P01LogY * q11EdgeS000G006082P01LogP6) / ((1 : Rat) - (q11EdgeS000G006082P01LogY ^ 2))))) + ((q11EdgeS000G006082P01LogUp - q11EdgeS000G006082P01LogDown) / q11EdgeS000G006082P01LogDown)) + ((q11EdgeS000G006082P01LogK : Rat) * L2.hi))) = q11EdgeS000G006082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G006082P01LogValue : QI := ⟨((1558469161655 : Rat) / 1099511627776), ((1558469161657 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082P01LogValue_exact : logI q11EdgeS000G006082P01LogArgument = q11EdgeS000G006082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P01LogArgument q11EdgeS000G006082P01LogK q11EdgeS000G006082P01LogPositive q11EdgeS000G006082P01LogValue q11EdgeS000G006082P01LogK_exact q11EdgeS000G006082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P01LogArgument = N3.frac (25791645419456545259419473943855039393437089) (6250310691371812185767580303992703006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250310691371812185767580303992703006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250310691371812185767580303992703006249999 rfl
  have hInt7 : (0 : Int) * 6250310691371812185767580303992703006250000 < (25791645419456545259419473943855039393437089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25791645419456545259419473943855039393437088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P01LogPositive.lo = N3.frac (1558469161655) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G006082P01LogPositive.hi = N3.frac (1558469161657) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082P01LogValue.lo = N3.frac (1558469161655) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G006082P01LogValue.hi = N3.frac (1558469161657) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558469161655 : Int) * 1099511627776 = (1558469161655 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G006082P01LogPositive.lo = q11EdgeS000G006082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1558469161657 : Int) * 1099511627776 = (1558469161657 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082P01LogPositive.hi = q11EdgeS000G006082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P01AtanMagnitude : Rat := ((5078467365383871553967 : Rat) / 28541867275000000000)
def q11EdgeS000G006082P01AtanReduced : Rat := ((28541867275000000000 : Rat) / 5078467365383871553967)
def q11EdgeS000G006082P01AtanRatio : Rat := ((28541867275000000000 : Rat) / 5078467365383871553967)
def q11EdgeS000G006082P01AtanDown : Rat := ((6179446019 : Rat) / 1099511627776)
def q11EdgeS000G006082P01AtanUp : Rat := ((1544861505 : Rat) / 274877906944)
def q11EdgeS000G006082P01AtanIndex : Nat := 0
theorem q11EdgeS000G006082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P01AtanArgument = q11EdgeS000G006082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P01AtanArgument = N3.frac (5078467365383871553967) (28541867275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28541867275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28541867274999999999 rfl
  have hInt5 : (0 : Int) * 28541867275000000000 ≤ (5078467365383871553967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078467365383871553967 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P01AtanMagnitude = N3.frac (5078467365383871553967) (28541867275000000000) := rfl
  have hInt8 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078467365383871553967 : Int) * 28541867275000000000 = (5078467365383871553967 : Int) * 28541867275000000000 := rfl
  have hBridge11 : q11EdgeS000G006082P01AtanArgument = q11EdgeS000G006082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P01AtanMagnitude = q11EdgeS000G006082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P01AtanMagnitude = N3.frac (5078467365383871553967) (28541867275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28541867275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28541867274999999999 rfl
  have hInt5 : (1 : Int) * 28541867275000000000 < (5078467365383871553967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5049925498108871553966 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 28541867275000000000 * (5078467365383871553967 : Int) = (28541867275000000000 : Int) * 1 * (5078467365383871553967 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P01AtanMagnitude) = N3.frac (28541867275000000000) (5078467365383871553967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P01AtanReduced = N3.frac (28541867275000000000) (5078467365383871553967) := rfl
  have hInt14 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28541867275000000000 : Int) * 5078467365383871553967 = (28541867275000000000 : Int) * 5078467365383871553967 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P01AtanMagnitude) = q11EdgeS000G006082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P01AtanIndex_exact : atIdx q11EdgeS000G006082P01AtanReduced = q11EdgeS000G006082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P01AtanReduced = N3.frac (28541867275000000000) (5078467365383871553967) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5078467365383871553967 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078467365383871553966 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (28541867275000000000 : Int) * 8 < (1 : Int) * 5078467365383871553967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4850132427183871553966 rfl
  have hBridge13 : q11EdgeS000G006082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P01AtanIndex]
theorem q11EdgeS000G006082P01AtanRatio_exact : (q11EdgeS000G006082P01AtanReduced - (q11EdgeS000G006082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P01AtanReduced * ((q11EdgeS000G006082P01AtanIndex : Rat) / 4)) = q11EdgeS000G006082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P01AtanReduced = N3.frac (28541867275000000000) (5078467365383871553967) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((28541867275000000000 : Int) * 1 - (0 : Int) * 5078467365383871553967) * (5078467365383871553967 : Int) = (28541867275000000000 : Int) * 5078467365383871553967 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P01AtanReduced - ((q11EdgeS000G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (28541867275000000000) (5078467365383871553967) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28541867275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5078467365383871553967 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P01AtanReduced * ((q11EdgeS000G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P01AtanReduced * ((q11EdgeS000G006082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (28541867275000000000 : Int) * 1 * (5078467365383871553967 : Int) = (28541867275000000000 : Int) * 5078467365383871553967 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P01AtanReduced - ((q11EdgeS000G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P01AtanReduced * ((q11EdgeS000G006082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (28541867275000000000) (5078467365383871553967) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P01AtanRatio = N3.frac (28541867275000000000) (5078467365383871553967) := rfl
  have hInt35 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5078467365383871553967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (28541867275000000000 : Int) * 5078467365383871553967 = (28541867275000000000 : Int) * 5078467365383871553967 := rfl
  have hBridge38 : ((q11EdgeS000G006082P01AtanReduced - ((q11EdgeS000G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P01AtanReduced * ((q11EdgeS000G006082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P01AtanDown_exact : rdn q11EdgeS000G006082P01AtanRatio = q11EdgeS000G006082P01AtanDown := by
  have hBridge1 : q11EdgeS000G006082P01AtanRatio = N3.frac (28541867275000000000) (5078467365383871553967) := rfl
  have hInt2 : 0 < (5078467365383871553967 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6179446019 : Int) * 5078467365383871553967 ≤ (28541867275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3659011949431278192627 rfl
  have hInt4 : (28541867275000000000 : Int) * 1099511627776 < ((6179446019 : Int)+1) * 5078467365383871553967 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1419455415952593361339 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P01AtanRatio) = N3.frac (6179446019) 1099511627776 := root129_rdn_cert (6179446019 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6179446019 : Int) * 1099511627776 = (6179446019 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P01AtanRatio) = q11EdgeS000G006082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P01AtanUp_exact : rup q11EdgeS000G006082P01AtanRatio = q11EdgeS000G006082P01AtanUp := by
  have hBridge1 : q11EdgeS000G006082P01AtanRatio = N3.frac (28541867275000000000) (5078467365383871553967) := rfl
  have hInt2 : 0 < (5078467365383871553967 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6179446020 : Int)-1) * 5078467365383871553967 < (28541867275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3659011949431278192626 rfl
  have hInt4 : (28541867275000000000 : Int) * 1099511627776 ≤ (6179446020 : Int) * 5078467365383871553967 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1419455415952593361340 rfl
  have hBridge5 : (rup q11EdgeS000G006082P01AtanRatio) = N3.frac (6179446020) 1099511627776 := root129_rup_cert (6179446020 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P01AtanUp = N3.frac (1544861505) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6179446020 : Int) * 274877906944 = (1544861505 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P01AtanRatio) = q11EdgeS000G006082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P01AtanH0 : Rat := ((8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G006082P01AtanH1 : Rat := ((2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G006082P01AtanH2 : Rat := ((1224397391487124264684005940509334935214153208763935941745421903966310256893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G006082P01AtanH3 : Rat := ((144685107598038752869528950738539323624475027822575 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G006082P01AtanH4 : Rat := ((13297840345783005307232687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P01AtanP1 : Rat := ((38185553101734948361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082P01AtanP2 : Rat := ((1458136465685419535532456984015336586321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082P01AtanP3 : Rat := ((55679747440006707041107224301352903938053690554400953969881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082P01AtanP4 : Rat := ((2126161952561566662636277378562897853592639902085962762464905842607981484315041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082P01AtanP5 : Rat := ((81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082P01AtanP6 : Rat := ((3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082P01AtanH6_exact : hsum (-q11EdgeS000G006082P01AtanDown ^ 2) 6 0 = q11EdgeS000G006082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge8 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (-38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P01AtanH5_exact : hsum (-q11EdgeS000G006082P01AtanDown ^ 2) 5 1 = q11EdgeS000G006082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge8 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (-38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-38185553101734948361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH6)) = q11EdgeS000G006082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P01AtanDown ^ 2) 5 0 q11EdgeS000G006082P01AtanH6 q11EdgeS000G006082P01AtanH5 q11EdgeS000G006082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f32148bd1d43f1f4 : q11EdgeS000G006082P01AtanH4 = N3.frac (13297840345783005307232687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanH4_exact : hsum (-q11EdgeS000G006082P01AtanDown ^ 2) 4 2 = q11EdgeS000G006082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge8 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (-38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P01AtanH4 = N3.frac (13297840345783005307232687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f32148bd1d43f1f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-38185553101734948361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-38185553101734948361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH5) = N3.frac (-38185553101734948361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-38185553101734948361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297840345783005307232687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH5)) = N3.frac (13297840345783005307232687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297840345783005307232687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297840345783005307232687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH5)) = q11EdgeS000G006082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P01AtanDown ^ 2) 4 1 q11EdgeS000G006082P01AtanH5 q11EdgeS000G006082P01AtanH4 q11EdgeS000G006082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cfd2106c3e8ae0f7 : q11EdgeS000G006082P01AtanH3 = N3.frac (144685107598038752869528950738539323624475027822575) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanH3_exact : hsum (-q11EdgeS000G006082P01AtanDown ^ 2) 3 3 = q11EdgeS000G006082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge8 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (-38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P01AtanH3 = N3.frac (144685107598038752869528950738539323624475027822575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfd2106c3e8ae0f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P01AtanH4 = N3.frac (13297840345783005307232687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f32148bd1d43f1f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-38185553101734948361 : Int) * (13297840345783005307232687 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-507785388662290376549671481813617351756276007 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH4) = N3.frac (-507785388662290376549671481813617351756276007) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-507785388662290376549671481813617351756276007 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685107598038752869528950738539323624475027822575 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH4)) = N3.frac (144685107598038752869528950738539323624475027822575) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685107598038752869528950738539323624475027822575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685107598038752869528950738539323624475027822575 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH4)) = q11EdgeS000G006082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P01AtanDown ^ 2) 3 2 q11EdgeS000G006082P01AtanH4 q11EdgeS000G006082P01AtanH3 q11EdgeS000G006082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5150c200dddff69d : q11EdgeS000G006082P01AtanH2 = N3.frac (1224397391487124264684005940509334935214153208763935941745421903966310256893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanH2_exact : hsum (-q11EdgeS000G006082P01AtanDown ^ 2) 2 4 = q11EdgeS000G006082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge8 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (-38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P01AtanH2 = N3.frac (1224397391487124264684005940509334935214153208763935941745421903966310256893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5150c200dddff69d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P01AtanH3 = N3.frac (144685107598038752869528950738539323624475027822575) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cfd2106c3e8ae0f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-38185553101734948361 : Int) * (144685107598038752869528950738539323624475027822575 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-5524880859215143443845501101519250858626354173599246570238705895049575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH3) = N3.frac (-5524880859215143443845501101519250858626354173599246570238705895049575) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-5524880859215143443845501101519250858626354173599246570238705895049575 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224397391487124264684005940509334935214153208763935941745421903966310256893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH3)) = N3.frac (1224397391487124264684005940509334935214153208763935941745421903966310256893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224397391487124264684005940509334935214153208763935941745421903966310256893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224397391487124264684005940509334935214153208763935941745421903966310256893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH3)) = q11EdgeS000G006082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P01AtanDown ^ 2) 2 3 q11EdgeS000G006082P01AtanH3 q11EdgeS000G006082P01AtanH2 q11EdgeS000G006082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ac505685e82782b : q11EdgeS000G006082P01AtanH1 = N3.frac (2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanH1_exact : hsum (-q11EdgeS000G006082P01AtanDown ^ 2) 1 5 = q11EdgeS000G006082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge8 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (-38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P01AtanH1 = N3.frac (2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ac505685e82782b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P01AtanH2 = N3.frac (1224397391487124264684005940509334935214153208763935941745421903966310256893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5150c200dddff69d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-38185553101734948361 : Int) * (1224397391487124264684005940509334935214153208763935941745421903966310256893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-46754291610257337822962825157651496503706041375840497562066196293848852137202141897713999302373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH2) = N3.frac (-46754291610257337822962825157651496503706041375840497562066196293848852137202141897713999302373) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-46754291610257337822962825157651496503706041375840497562066196293848852137202141897713999302373 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH2)) = N3.frac (2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH2)) = q11EdgeS000G006082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P01AtanDown ^ 2) 1 4 q11EdgeS000G006082P01AtanH2 q11EdgeS000G006082P01AtanH1 q11EdgeS000G006082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6a9fdcd08904e7af : q11EdgeS000G006082P01AtanH0 = N3.frac (8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanH0_exact : hsum (-q11EdgeS000G006082P01AtanDown ^ 2) 0 6 = q11EdgeS000G006082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge8 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (-38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P01AtanH0 = N3.frac (8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a9fdcd08904e7af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P01AtanH1 = N3.frac (2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ac505685e82782b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-38185553101734948361 : Int) * (2467018272197040887828427107800675040869620017280558108791270990838369934424502633134623496412442907 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-94204457235930507792948854971790015448858296823540024524558351205160863945072239172293453292362097453419718901505725427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH1) = N3.frac (-94204457235930507792948854971790015448858296823540024524558351205160863945072239172293453292362097453419718901505725427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-94204457235930507792948854971790015448858296823540024524558351205160863945072239172293453292362097453419718901505725427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH1)) = N3.frac (8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P01AtanDown ^ 2)) * q11EdgeS000G006082P01AtanH1)) = q11EdgeS000G006082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P01AtanDown ^ 2) 0 5 q11EdgeS000G006082P01AtanH1 q11EdgeS000G006082P01AtanH0 q11EdgeS000G006082P01AtanH1_exact hBridge33
theorem q11EdgeS000G006082P01AtanP0_exact : (q11EdgeS000G006082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84c7266fb85c5205 : q11EdgeS000G006082P01AtanP1 = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanP1_exact : (q11EdgeS000G006082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P01AtanP1 = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84c7266fb85c5205
  have hBridge2 : q11EdgeS000G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge10 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (38185553101734948361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P01AtanP0 * (q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38185553101734948361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (38185553101734948361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P01AtanP0 * (q11EdgeS000G006082P01AtanDown ^ 2)) = q11EdgeS000G006082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01AtanDown ^ 2) 0 q11EdgeS000G006082P01AtanP0 q11EdgeS000G006082P01AtanP1 q11EdgeS000G006082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c6a236ec5b915fa5 : q11EdgeS000G006082P01AtanP2 = N3.frac (1458136465685419535532456984015336586321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanP2_exact : (q11EdgeS000G006082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P01AtanP2 = N3.frac (1458136465685419535532456984015336586321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6a236ec5b915fa5
  have hBridge2 : q11EdgeS000G006082P01AtanP1 = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84c7266fb85c5205
  have hBridge3 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge10 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38185553101734948361 : Int) * (38185553101734948361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1458136465685419535532456984015336586321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P01AtanP1 * (q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (1458136465685419535532456984015336586321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1458136465685419535532456984015336586321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1458136465685419535532456984015336586321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P01AtanP1 * (q11EdgeS000G006082P01AtanDown ^ 2)) = q11EdgeS000G006082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01AtanDown ^ 2) 1 q11EdgeS000G006082P01AtanP1 q11EdgeS000G006082P01AtanP2 q11EdgeS000G006082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b82a197f959b9ab : q11EdgeS000G006082P01AtanP3 = N3.frac (55679747440006707041107224301352903938053690554400953969881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanP3_exact : (q11EdgeS000G006082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P01AtanP3 = N3.frac (55679747440006707041107224301352903938053690554400953969881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b82a197f959b9ab
  have hBridge2 : q11EdgeS000G006082P01AtanP2 = N3.frac (1458136465685419535532456984015336586321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6a236ec5b915fa5
  have hBridge3 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge10 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1458136465685419535532456984015336586321 : Int) * (38185553101734948361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (55679747440006707041107224301352903938053690554400953969881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P01AtanP2 * (q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (55679747440006707041107224301352903938053690554400953969881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55679747440006707041107224301352903938053690554400953969881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (55679747440006707041107224301352903938053690554400953969881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P01AtanP2 * (q11EdgeS000G006082P01AtanDown ^ 2)) = q11EdgeS000G006082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01AtanDown ^ 2) 2 q11EdgeS000G006082P01AtanP2 q11EdgeS000G006082P01AtanP3 q11EdgeS000G006082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8adc08ac9acf9ae4 : q11EdgeS000G006082P01AtanP4 = N3.frac (2126161952561566662636277378562897853592639902085962762464905842607981484315041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanP4_exact : (q11EdgeS000G006082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P01AtanP4 = N3.frac (2126161952561566662636277378562897853592639902085962762464905842607981484315041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8adc08ac9acf9ae4
  have hBridge2 : q11EdgeS000G006082P01AtanP3 = N3.frac (55679747440006707041107224301352903938053690554400953969881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b82a197f959b9ab
  have hBridge3 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge10 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55679747440006707041107224301352903938053690554400953969881 : Int) * (38185553101734948361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2126161952561566662636277378562897853592639902085962762464905842607981484315041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P01AtanP3 * (q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (2126161952561566662636277378562897853592639902085962762464905842607981484315041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2126161952561566662636277378562897853592639902085962762464905842607981484315041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2126161952561566662636277378562897853592639902085962762464905842607981484315041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P01AtanP3 * (q11EdgeS000G006082P01AtanDown ^ 2)) = q11EdgeS000G006082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01AtanDown ^ 2) 3 q11EdgeS000G006082P01AtanP3 q11EdgeS000G006082P01AtanP4 q11EdgeS000G006082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a2b02900f7f398d9 : q11EdgeS000G006082P01AtanP5 = N3.frac (81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanP5_exact : (q11EdgeS000G006082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P01AtanP5 = N3.frac (81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2b02900f7f398d9
  have hBridge2 : q11EdgeS000G006082P01AtanP4 = N3.frac (2126161952561566662636277378562897853592639902085962762464905842607981484315041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8adc08ac9acf9ae4
  have hBridge3 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge10 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2126161952561566662636277378562897853592639902085962762464905842607981484315041 : Int) * (38185553101734948361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P01AtanP4 * (q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P01AtanP4 * (q11EdgeS000G006082P01AtanDown ^ 2)) = q11EdgeS000G006082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01AtanDown ^ 2) 4 q11EdgeS000G006082P01AtanP4 q11EdgeS000G006082P01AtanP5 q11EdgeS000G006082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af445c0e84073bf6 : q11EdgeS000G006082P01AtanP6 = N3.frac (3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanP6_exact : (q11EdgeS000G006082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P01AtanP6 = N3.frac (3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af445c0e84073bf6
  have hBridge2 : q11EdgeS000G006082P01AtanP5 = N3.frac (81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2b02900f7f398d9
  have hBridge3 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6179446019 : Int) * (6179446019 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (38185553101734948361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P01AtanDown ^ 2) = (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanDown) := pow_two q11EdgeS000G006082P01AtanDown
  have hBridge10 : (q11EdgeS000G006082P01AtanDown ^ 2) = N3.frac (38185553101734948361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81188670142428166010104605658375387055316852916783300390513590515252840164780856675907827590597801 : Int) * (38185553101734948361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P01AtanP5 * (q11EdgeS000G006082P01AtanDown ^ 2)) = N3.frac (3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P01AtanP5 * (q11EdgeS000G006082P01AtanDown ^ 2)) = q11EdgeS000G006082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P01AtanDown ^ 2) 5 q11EdgeS000G006082P01AtanP5 q11EdgeS000G006082P01AtanP6 q11EdgeS000G006082P01AtanP5_exact hBridge19
def q11EdgeS000G006082P01AtanSeries : QI := ⟨((868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Rat) / (45045 * 2 ^ 520)), ((868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P01AtanShifted : QI := ⟨((868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Rat) / (45045 * 2 ^ 520)), ((868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P01AtanPositive : QI := ⟨((4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G006082P01AtanValue : QI := ⟨((1720929445219 : Rat) / 1099511627776), ((1720929445221 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ece16b92798510b1 : q11EdgeS000G006082P01AtanSeries.lo = N3.frac (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_773155ff186db33e : q11EdgeS000G006082P01AtanSeries.hi = N3.frac (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanSeries_exact : atser q11EdgeS000G006082P01AtanRatio = q11EdgeS000G006082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P01AtanRatio q11EdgeS000G006082P01AtanDown q11EdgeS000G006082P01AtanUp q11EdgeS000G006082P01AtanH0 q11EdgeS000G006082P01AtanP6 q11EdgeS000G006082P01AtanSeries
    q11EdgeS000G006082P01AtanDown_exact q11EdgeS000G006082P01AtanUp_exact q11EdgeS000G006082P01AtanH0_exact q11EdgeS000G006082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P01AtanDown = N3.frac (6179446019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P01AtanUp = N3.frac (1544861505) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G006082P01AtanH0 = N3.frac (8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6a9fdcd08904e7af
  have hBridge7 : q11EdgeS000G006082P01AtanP6 = N3.frac (3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af445c0e84073bf6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6179446019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6179446019 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6179446019 : Int) * (8947401623113902332649966982135464354536981713856435931933710112062138849424409667152548855662385223827951071166668558822413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (55289985340345342153048652188238439324359956239965950157116319923882427793700908759110933091825931979428056187647655711307627340823847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanH0) = N3.frac (55289985340345342153048652188238439324359956239965950157116319923882427793700908759110933091825931979428056187647655711307627340823847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6179446019 : Int) * (3100234274982933446309839939101920697159404028073081188558858703296535901850715213005849358380459584494111333855154161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19157730348510639377741290652210566287315383829688765791703827761269280955181976855311732841357835266792530410934012302822735059 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanP6) = N3.frac (19157730348510639377741290652210566287315383829688765791703827761269280955181976855311732841357835266792530410934012302822735059) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19157730348510639377741290652210566287315383829688765791703827761269280955181976855311732841357835266792530410934012302822735059 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (19157730348510639377741290652210566287315383829688765791703827761269280955181976855311732841357835266792530410934012302822735059 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanP6) / (13 : Rat)) = N3.frac (19157730348510639377741290652210566287315383829688765791703827761269280955181976855311732841357835266792530410934012302822735059) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((55289985340345342153048652188238439324359956239965950157116319923882427793700908759110933091825931979428056187647655711307627340823847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (19157730348510639377741290652210566287315383829688765791703827761269280955181976855311732841357835266792530410934012302822735059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanH0) - ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanP6) / (13 : Rat))) = N3.frac (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((55289985340345342153048652188238439324359956239965950157116319923882427793700908759110933091825931979428056187647655711307627340823847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (19157730348510639377741290652210566287315383829688765791703827761269280955181976855311732841357835266792530410934012302822735059 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868939380972751719338013701311773433429917436471143830285328191316541360626114477067555904374347589235532244668185799141271421781009100509284145509178763707371 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanH0) + ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanP6) / (13 : Rat))) = N3.frac (868939380972751719338013701311773433429917436471143830285328191316541360626114477067555904374347589235532244668185799141271421781009100509284145509178763707371) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1544861505 : Int) * 1099511627776 - (6179446019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082P01AtanUp - q11EdgeS000G006082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((868939380972751719338013701311773433429917436471143830285328191316541360626114477067555904374347589235532244668185799141271421781009100509284145509178763707371 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanH0) + ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P01AtanUp - q11EdgeS000G006082P01AtanDown)) = N3.frac (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P01AtanSeries.lo = N3.frac (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ece16b92798510b1
  have hBridge52 : q11EdgeS000G006082P01AtanSeries.hi = N3.frac (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_773155ff186db33e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanH0) - ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanP6) / (13 : Rat))) = q11EdgeS000G006082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanH0) + ((q11EdgeS000G006082P01AtanDown * q11EdgeS000G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P01AtanUp - q11EdgeS000G006082P01AtanDown)) = q11EdgeS000G006082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c2cfd0c6e74e5e1 : q11EdgeS000G006082P01AtanShifted.lo = N3.frac (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_944e3d22547f40ba : q11EdgeS000G006082P01AtanShifted.hi = N3.frac (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanShifted_exact : atanS q11EdgeS000G006082P01AtanReduced = q11EdgeS000G006082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P01AtanReduced q11EdgeS000G006082P01AtanRatio q11EdgeS000G006082P01AtanIndex q11EdgeS000G006082P01AtanSeries q11EdgeS000G006082P01AtanShifted
    q11EdgeS000G006082P01AtanIndex_exact q11EdgeS000G006082P01AtanRatio_exact q11EdgeS000G006082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P01AtanSeries.lo = N3.frac (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ece16b92798510b1
  have hBridge5 : q11EdgeS000G006082P01AtanSeries.hi = N3.frac (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_773155ff186db33e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P01AtanSeries.lo) = N3.frac (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P01AtanSeries.hi) = N3.frac (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P01AtanShifted.lo = N3.frac (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2cfd0c6e74e5e1
  have hBridge17 : q11EdgeS000G006082P01AtanShifted.hi = N3.frac (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_944e3d22547f40ba
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P01AtanSeries.lo) = q11EdgeS000G006082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P01AtanSeries.hi) = q11EdgeS000G006082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_122a8c41009a144b : q11EdgeS000G006082P01AtanPositive.lo = N3.frac (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90c24538e92ed241 : q11EdgeS000G006082P01AtanPositive.hi = N3.frac (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P01AtanPositive_exact : atanP q11EdgeS000G006082P01AtanMagnitude = q11EdgeS000G006082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P01AtanMagnitude q11EdgeS000G006082P01AtanReduced q11EdgeS000G006082P01AtanShifted q11EdgeS000G006082P01AtanPositive
    q11EdgeS000G006082P01AtanReduced_exact q11EdgeS000G006082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P01AtanMagnitude = N3.frac (5078467365383871553967) (28541867275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28541867275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28541867274999999999 rfl
  have hInt7 : (1 : Int) * 28541867275000000000 < (5078467365383871553967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5049925498108871553966 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P01AtanShifted.lo = N3.frac (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c2cfd0c6e74e5e1
  have hBridge24 : q11EdgeS000G006082P01AtanShifted.hi = N3.frac (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_944e3d22547f40ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (868939381113370882786997571374357480645950612713589433621671816806992085872439347042692246732666777648027240509080203253635183109334554573757686320800604685291 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P01AtanShifted.hi) = N3.frac (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (868939380972751719338013701179010362114738705583396686065508966945445750686371330131048377988751472216121145060875490550661623382136864761511440250617209748501 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P01AtanShifted.lo) = N3.frac (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P01AtanPositive.lo = N3.frac (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_122a8c41009a144b
  have hBridge46 : q11EdgeS000G006082P01AtanPositive.hi = N3.frac (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90c24538e92ed241
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P01AtanShifted.hi) = q11EdgeS000G006082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P01AtanShifted.lo) = q11EdgeS000G006082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P01AtanValue_exact : atanI q11EdgeS000G006082P01AtanArgument = q11EdgeS000G006082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P01AtanArgument q11EdgeS000G006082P01AtanMagnitude q11EdgeS000G006082P01AtanPositive q11EdgeS000G006082P01AtanValue
    q11EdgeS000G006082P01AtanMagnitude_exact q11EdgeS000G006082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P01AtanArgument = N3.frac (5078467365383871553967) (28541867275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28541867275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28541867274999999999 rfl
  have hInt7 : (0 : Int) * 28541867275000000000 ≤ (5078467365383871553967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078467365383871553967 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P01AtanPositive.lo = N3.frac (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_122a8c41009a144b
  have hBridge10 : q11EdgeS000G006082P01AtanPositive.hi = N3.frac (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90c24538e92ed241
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1720929445219 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1863849912597442994453298235856505974851956423519050662089627739622303339169607977712903719334233088760908370707632446273992595358193653883858918094246918080112748749737951232 rfl
  have hInt13 : (4615700892286464107621123465498953305112579704481148696708979045732949637695147282673159096821230011312044318284343106460368536285204045527691550478776566162427853239642093057 : Int) * 1099511627776 < ((1720929445219 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1085147686056191216241584362015478101380016395761146406755869453895503598011363328781434306842173966416325443022886421698211231063994496717884752411021920319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P01AtanPositive.lo) = N3.frac (1720929445219) 1099511627776 := root129_rdn_cert (1720929445219 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1720929445221 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1863849928809728747253404126300259599536167640090714457885333524427708321475532203166734088810848368841589746347232639150865562453317205225466976533079385785878453218101428223 rfl
  have hInt17 : (4615700892289146205327385022061316079104347801612243555665047411451770864112717435589288702123740918439454402874915325618071065059346708108905532983503004407974833005742655999 : Int) * 1099511627776 ≤ (1720929445221 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1085147669843905463441478471571724476695805179189482610960163669090098615705439103327603937365558686335644067383286228821338263968870945376276693972189452614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G006082P01AtanPositive.hi) = N3.frac (1720929445221) 1099511627776 := root129_rup_cert (1720929445221 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P01AtanValue.lo = N3.frac (1720929445219) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082P01AtanValue.hi = N3.frac (1720929445221) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720929445219 : Int) * 1099511627776 = (1720929445219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P01AtanPositive.lo) = q11EdgeS000G006082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720929445221 : Int) * 1099511627776 = (1720929445221 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P01AtanPositive.hi) = q11EdgeS000G006082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P01 : EV := ⟨⟨((-630943514297 : Rat) / 1099511627776), ((-315471757147 : Rat) / 549755813888)⟩, ⟨((1558469161655 : Rat) / 2199023255552), ((1558469161657 : Rat) / 2199023255552)⟩, ⟨((1720929445219 : Rat) / 1099511627776), ((1720929445221 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082P01AtU_exact : edge q11EdgeS000G006082P01U q11EdgeS000G006082Y = q11EdgeS000G006082P01 := by
  refine q11Edge082_exact q11EdgeS000G006082P01U q11EdgeS000G006082Y q11EdgeS000G006082P01LogArgument q11EdgeS000G006082P01AtanArgument q11EdgeS000G006082P01LogValue q11EdgeS000G006082P01AtanValue q11EdgeS000G006082P01
    q11EdgeS000G006082P01LogArgument_exact q11EdgeS000G006082P01AtanArgument_exact q11EdgeS000G006082P01LogValue_exact q11EdgeS000G006082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P01U = N3.frac (5078467365383871553967) (2500062137502148602500) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (2500062137502148602500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500062137502148602499 rfl
  have hInt18 : (0 : Int) * 2500062137502148602500 ≤ (5078467365383871553967 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5078467365383871553967 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P01LogValue.lo = N3.frac (1558469161655) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G006082P01LogValue.hi = N3.frac (1558469161657) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558469161655 : Int) * (2199023255552 : Int) = (1558469161655 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.lo) = N3.frac (1558469161655) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1558469161657 : Int) * (2199023255552 : Int) = (1558469161657 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.hi) = N3.frac (1558469161657) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P01AtanValue.lo = N3.frac (1720929445219) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082P01AtanValue.hi = N3.frac (1720929445221) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558469161655 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640554093897 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640554093897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5078467365383871553967 : Int) * (-640554093897 : Int) * (5497694780692266689264437166080000 : Int) = (-3253033061618950666829165020839399 : Int) * 2500062137502148602500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3253033061618950666829165020839399) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1720929445219 : Int) * (8590148094831666701975683072 : Int) = (153495436922125254088203125 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P01AtanValue.lo) = N3.frac (153495436922125254088203125) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3253033061618950666829165020839399 : Int) * 8590148094831666701975683072 + (153495436922125254088203125 : Int) * 5497694780692266689264437166080000) * (5497694780692266689264437166080000 : Int) = (-3154795981988790504212715020839399 : Int) * 5497694780692266689264437166080000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P01AtanValue.lo)) = N3.frac (-3154795981988790504212715020839399) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1558469161657 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640554093895 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.hi) - (1 : Rat)) = N3.frac (-640554093895) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5078467365383871553967 : Int) * (-640554093895 : Int) * (1099538956138453337852887433216000 : Int) = (-650606612321758746419679455546293 : Int) * 2500062137502148602500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.hi) - (1 : Rat))) = N3.frac (-650606612321758746419679455546293) (1099538956138453337852887433216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1720929445221 : Int) * (8590148094831666701975683072 : Int) = (153495436922303640758671875 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P01AtanValue.hi) = N3.frac (153495436922303640758671875) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-650606612321758746419679455546293 : Int) * 8590148094831666701975683072 + (153495436922303640758671875 : Int) * 1099538956138453337852887433216000) * (1099538956138453337852887433216000 : Int) = (-630959196395703880402569455546293 : Int) * 1099538956138453337852887433216000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P01AtanValue.hi)) = N3.frac (-630959196395703880402569455546293) (1099538956138453337852887433216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497694780692266689264437166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-630943514297 : Int) * 5497694780692266689264437166080000 ≤ (-3154795981988790504212715020839399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4574022342879189590721287082213376 rfl
  have hInt80 : (-3154795981988790504212715020839399 : Int) * 1099511627776 < ((-630943514297 : Int)+1) * 5497694780692266689264437166080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923672437813077098543150083866623 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P01AtanValue.lo))) = N3.frac (-630943514297) 1099511627776 := root129_rdn_cert (-630943514297 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1099538956138453337852887433216000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-630943514294 : Int)-1) * 1099538956138453337852887433216000 < (-630959196395703880402569455546293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974365816064978585742466070085631 rfl
  have hInt84 : (-630959196395703880402569455546293 : Int) * 1099511627776 ≤ (-630943514294 : Int) * 1099538956138453337852887433216000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125173140073474752110421363130368 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P01AtanValue.hi))) = N3.frac (-630943514294) 1099511627776 := root129_rup_cert (-630943514294 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P01.g.lo = N3.frac (-630943514297) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-630943514297 : Int) * 1099511627776 = (-630943514297 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P01AtanValue.lo))) = q11EdgeS000G006082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P01.g.hi = N3.frac (-315471757147) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-630943514294 : Int) * 549755813888 = (-315471757147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P01AtanValue.hi))) = q11EdgeS000G006082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P01.l.lo = N3.frac (1558469161655) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558469161655 : Int) * 2199023255552 = (1558469161655 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.lo) = q11EdgeS000G006082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P01.l.hi = N3.frac (1558469161657) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1558469161657 : Int) * 2199023255552 = (1558469161657 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P01LogValue.hi) = q11EdgeS000G006082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P01.a.lo = N3.frac (1720929445219) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720929445219 : Int) * 1099511627776 = (1720929445219 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082P01AtanValue.lo = q11EdgeS000G006082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P01.a.hi = N3.frac (1720929445221) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720929445221 : Int) * 1099511627776 = (1720929445221 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082P01AtanValue.hi = q11EdgeS000G006082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P01_exact : edge (q11EdgeS000G006082X - pinnedEdge 1) q11EdgeS000G006082Y = q11EdgeS000G006082P01 := by
  rw [q11EdgeS000G006082P01U_exact]
  exact q11EdgeS000G006082P01AtU_exact

end Li2Lean.P0.Q11Data
end
