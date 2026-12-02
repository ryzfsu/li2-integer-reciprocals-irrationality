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
def q11EdgeS000G006082P05U : Rat := ((3828436296632797252717 : Rat) / 2500062137502148602500)
def q11EdgeS000G006082P05LogArgument : Rat := ((14657739115562991272947752195510182763882089 : Rat) / 6250310691371812185767580303992703006250000)
def q11EdgeS000G006082P05AtanArgument : Rat := ((3828436296632797252717 : Rat) / 28541867275000000000)
theorem q11EdgeS000G006082P05U_exact : q11EdgeS000G006082X - pinnedEdge 5 = q11EdgeS000G006082P05U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (28 : Int) * 5000124275004297205000) * (2500062137502148602500 : Int) = (3828436296632797252717 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 5) = N3.frac (3828436296632797252717) (2500062137502148602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P05U = N3.frac (3828436296632797252717) (2500062137502148602500) := rfl
  have hInt9 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3828436296632797252717 : Int) * 2500062137502148602500 = (3828436296632797252717 : Int) * 2500062137502148602500 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 5) = q11EdgeS000G006082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P05LogArgument_exact : q11EdgeS000G006082P05U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P05LogArgument := by
  have hBridge1 : q11EdgeS000G006082P05U = N3.frac (3828436296632797252717) (2500062137502148602500) := rfl
  have hInt2 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3828436296632797252717 : Int) * (3828436296632797252717 : Int) * (6250310691371812185767580303992703006250000 : Int) = (14656924477375447557022127195510182763882089 : Int) * 2500062137502148602500 * 2500062137502148602500 := rfl
  have hBridge6 : (q11EdgeS000G006082P05U * q11EdgeS000G006082P05U) = N3.frac (14656924477375447557022127195510182763882089) (6250310691371812185767580303992703006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05U ^ 2) = (q11EdgeS000G006082P05U * q11EdgeS000G006082P05U) := pow_two q11EdgeS000G006082P05U
  have hBridge8 : (q11EdgeS000G006082P05U ^ 2) = N3.frac (14656924477375447557022127195510182763882089) (6250310691371812185767580303992703006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14656924477375447557022127195510182763882089 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 6250310691371812185767580303992703006250000) * (6250310691371812185767580303992703006250000 : Int) = (14657739115562991272947752195510182763882089 : Int) * 6250310691371812185767580303992703006250000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P05U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (14657739115562991272947752195510182763882089) (6250310691371812185767580303992703006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P05LogArgument = N3.frac (14657739115562991272947752195510182763882089) (6250310691371812185767580303992703006250000) := rfl
  have hInt23 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14657739115562991272947752195510182763882089 : Int) * 6250310691371812185767580303992703006250000 = (14657739115562991272947752195510182763882089 : Int) * 6250310691371812185767580303992703006250000 := rfl
  have hBridge26 : ((q11EdgeS000G006082P05U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P05AtanArgument_exact : q11EdgeS000G006082P05U / q11EdgeS000G006082Y = q11EdgeS000G006082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P05U = N3.frac (3828436296632797252717) (2500062137502148602500) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3828436296632797252717 : Int) * 1000024855000859441 * (28541867275000000000 : Int) = (3828436296632797252717 : Int) * 2500062137502148602500 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P05U / q11EdgeS000G006082Y) = N3.frac (3828436296632797252717) (28541867275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P05AtanArgument = N3.frac (3828436296632797252717) (28541867275000000000) := rfl
  have hInt10 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3828436296632797252717 : Int) * 28541867275000000000 = (3828436296632797252717 : Int) * 28541867275000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P05U / q11EdgeS000G006082Y) = q11EdgeS000G006082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P05LogK : Int := 1
def q11EdgeS000G006082P05LogDown : Rat := ((1289244278425 : Rat) / 1099511627776)
def q11EdgeS000G006082P05LogUp : Rat := ((644622139213 : Rat) / 549755813888)
def q11EdgeS000G006082P05LogY : Rat := ((189732650649 : Rat) / 2388755906201)
theorem q11EdgeS000G006082P05LogK_exact : logRed q11EdgeS000G006082P05LogArgument = q11EdgeS000G006082P05LogK := by
  have hBridge1 : q11EdgeS000G006082P05LogArgument = N3.frac (14657739115562991272947752195510182763882089) (6250310691371812185767580303992703006250000) := rfl
  have hInt2 : (6250310691371812185767580303992703006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1056796329465724392521878460756135986510809 : Int) * 14657739115562991272947752195510182763882089 + (-2478315984672012924031833145647660998006816 : Int) * 6250310691371812185767580303992703006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P05LogArgument.num = (14657739115562991272947752195510182763882089 : Int) ∧ q11EdgeS000G006082P05LogArgument.den = (6250310691371812185767580303992703006250000 : Nat) := N3.canonical hInt2 (1056796329465724392521878460756135986510809) (-2478315984672012924031833145647660998006816) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14657739115562991272947752195510182763882089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14657739115562991272947752195510182763882089 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14657739115562991272947752195510182763882089 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6250310691371812185767580303992703006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6250310691371812185767580303992703006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6250310691371812185767580303992703006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12500621382743624371535160607985406012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14657739115562991272947752195510182763882089 : Int) * 1 * (12500621382743624371535160607985406012500000 : Int) = (14657739115562991272947752195510182763882089 : Int) * 6250310691371812185767580303992703006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P05LogArgument / pow2z (1 : Int)) = N3.frac (14657739115562991272947752195510182763882089) (12500621382743624371535160607985406012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12500621382743624371535160607985406012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500621382743624371535160607985406012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14657739115562991272947752195510182763882089 : Int) * 3 ≤ (4 : Int) * 12500621382743624371535160607985406012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6029268184285523667297385845411075758353733 rfl
  have hBridge42 : (q11EdgeS000G006082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12500621382743624371535160607985406012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500621382743624371535160607985406012499999 rfl
  have hInt45 : (2 : Int) * 12500621382743624371535160607985406012500000 ≤ (14657739115562991272947752195510182763882089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18971974581201725075772935370559736266646267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14657739115562991272947752195510182763882089 : Int) - (Nat.log2 6250310691371812185767580303992703006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G006082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G006082P05LogDown_exact : rdn (q11EdgeS000G006082P05LogArgument / pow2z q11EdgeS000G006082P05LogK) = q11EdgeS000G006082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogArgument = N3.frac (14657739115562991272947752195510182763882089) (6250310691371812185767580303992703006250000) := rfl
  have hInt10 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500621382743624371535160607985406012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14657739115562991272947752195510182763882089 : Int) * 1 * (12500621382743624371535160607985406012500000 : Int) = (14657739115562991272947752195510182763882089 : Int) * 6250310691371812185767580303992703006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P05LogArgument / pow2z q11EdgeS000G006082P05LogK) = N3.frac (14657739115562991272947752195510182763882089) (12500621382743624371535160607985406012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500621382743624371535160607985406012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1289244278425 : Int) * 12500621382743624371535160607985406012500000 ≤ (14657739115562991272947752195510182763882089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9181359533373082727049781983035307008804064 rfl
  have hInt18 : (14657739115562991272947752195510182763882089 : Int) * 1099511627776 < ((1289244278425 : Int)+1) * 12500621382743624371535160607985406012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3319261849370541644485378624950099003695935 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P05LogArgument / pow2z q11EdgeS000G006082P05LogK)) = N3.frac (1289244278425) 1099511627776 := root129_rdn_cert (1289244278425 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P05LogDown = N3.frac (1289244278425) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289244278425 : Int) * 1099511627776 = (1289244278425 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P05LogArgument / pow2z q11EdgeS000G006082P05LogK)) = q11EdgeS000G006082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P05LogUp_exact : rup (q11EdgeS000G006082P05LogArgument / pow2z q11EdgeS000G006082P05LogK) = q11EdgeS000G006082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G006082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogArgument = N3.frac (14657739115562991272947752195510182763882089) (6250310691371812185767580303992703006250000) := rfl
  have hInt10 : (6250310691371812185767580303992703006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500621382743624371535160607985406012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14657739115562991272947752195510182763882089 : Int) * 1 * (12500621382743624371535160607985406012500000 : Int) = (14657739115562991272947752195510182763882089 : Int) * 6250310691371812185767580303992703006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P05LogArgument / pow2z q11EdgeS000G006082P05LogK) = N3.frac (14657739115562991272947752195510182763882089) (12500621382743624371535160607985406012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500621382743624371535160607985406012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1289244278426 : Int)-1) * 12500621382743624371535160607985406012500000 < (14657739115562991272947752195510182763882089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9181359533373082727049781983035307008804063 rfl
  have hInt18 : (14657739115562991272947752195510182763882089 : Int) * 1099511627776 ≤ (1289244278426 : Int) * 12500621382743624371535160607985406012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3319261849370541644485378624950099003695936 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P05LogArgument / pow2z q11EdgeS000G006082P05LogK)) = N3.frac (1289244278426) 1099511627776 := root129_rup_cert (1289244278426 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P05LogUp = N3.frac (644622139213) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289244278426 : Int) * 549755813888 = (644622139213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P05LogArgument / pow2z q11EdgeS000G006082P05LogK)) = q11EdgeS000G006082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P05LogY_exact : logCoordinate q11EdgeS000G006082P05LogDown = q11EdgeS000G006082P05LogY := by
  have hBridge1 : q11EdgeS000G006082P05LogDown = N3.frac (1289244278425) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1289244278425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (189732650649 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P05LogDown - (1 : Rat)) = N3.frac (189732650649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1289244278425 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2388755906201 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P05LogDown + (1 : Rat)) = N3.frac (2388755906201) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (189732650649 : Int) * 1099511627776 * (2388755906201 : Int) = (189732650649 : Int) * 1099511627776 * (2388755906201 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P05LogDown - (1 : Rat)) / (q11EdgeS000G006082P05LogDown + (1 : Rat))) = N3.frac (189732650649) (2388755906201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P05LogDown = ((q11EdgeS000G006082P05LogDown - (1 : Rat)) / (q11EdgeS000G006082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P05LogDown = N3.frac (189732650649) (2388755906201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt23 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189732650649 : Int) * 2388755906201 = (189732650649 : Int) * 2388755906201 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P05LogDown = q11EdgeS000G006082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P05LogH0 : Rat := ((333423505994982775277360977723691946826244465684673866533768662321932680585298992590369384711726621135400094793998568241292116 : Rat) / 332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055)
def q11EdgeS000G006082P05LogH1 : Rat := ((58530885702739673178384357988125398527715850427212090851267534698160150077661775565696668690087786583 : Rat) / 174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165)
def q11EdgeS000G006082P05LogH2 : Rat := ((2052984016679606563508323923992859532688403860325684367498342153905399394976 : Rat) / 10218645489395938046782283363710700180328289314312973142249563191708962046055)
def q11EdgeS000G006082P05LogH3 : Rat := ((51418388381434384735569046803677442307667326773553 : Rat) / 358162226032439618186075539662818632514724388912811)
def q11EdgeS000G006082P05LogH4 : Rat := ((63091688882012427133867220 : Rat) / 564909323161605910314987699)
def q11EdgeS000G006082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P05LogP1 : Rat := ((35998478722295480121201 : Rat) / 5706154779410160710252401)
def q11EdgeS000G006082P05LogP2 : Rat := ((1295890470319560422995743667672268957649682401 : Rat) / 32560202366585419835097776332983512046793126264801)
def q11EdgeS000G006082P05LogP3 : Rat := ((46650085522224178300838842524254238507844141339609369613946636683601 : Rat) / 185793554352653419032405152067467276005968896623872238949992058031072037201)
def q11EdgeS000G006082P05LogP4 : Rat := ((1679332111065051513600825002943899469271975547282724216111736906133599403625138736169124801 : Rat) / 1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601)
def q11EdgeS000G006082P05LogP5 : Rat := ((60453401267842806925907425084555632676097759166745495521836298247502643158654427170363748254694677280633575006001 : Rat) / 6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001)
def q11EdgeS000G006082P05LogP6 : Rat := ((2176230479230829886296667552102468161906643427372328772386484736615482781533833531539525124159165284503098407992449210643565099782327201 : Rat) / 34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401)
theorem q11EdgeS000G006082P05LogH6_exact : hsum (q11EdgeS000G006082P05LogY ^ 2) 6 0 = q11EdgeS000G006082P05LogH6 := by
  have hBridge1 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt2 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge6 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge8 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P05LogH5_exact : hsum (q11EdgeS000G006082P05LogY ^ 2) 5 1 = q11EdgeS000G006082P05LogH5 := by
  have hBridge1 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt2 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge6 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge8 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35998478722295480121201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5706154779410160710252401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH6)) = q11EdgeS000G006082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 5 0 q11EdgeS000G006082P05LogH6 q11EdgeS000G006082P05LogH5 q11EdgeS000G006082P05LogH6_exact hBridge32
theorem q11EdgeS000G006082P05LogH4_exact : hsum (q11EdgeS000G006082P05LogY ^ 2) 4 2 = q11EdgeS000G006082P05LogH4 := by
  have hBridge1 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt2 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge6 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge8 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogH4 = N3.frac (63091688882012427133867220) (564909323161605910314987699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62767702573511767812776411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35998478722295480121201 : Int) * (1 : Int) * (62767702573511767812776411 : Int) = (35998478722295480121201 : Int) * 5706154779410160710252401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH5) = N3.frac (35998478722295480121201) (62767702573511767812776411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62767702573511767812776411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564909323161605910314987699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62767702573511767812776411 + (35998478722295480121201 : Int) * 9) * (564909323161605910314987699 : Int) = (63091688882012427133867220 : Int) * 9 * 62767702573511767812776411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH5)) = N3.frac (63091688882012427133867220) (564909323161605910314987699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564909323161605910314987699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564909323161605910314987699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63091688882012427133867220 : Int) * 564909323161605910314987699 = (63091688882012427133867220 : Int) * 564909323161605910314987699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH5)) = q11EdgeS000G006082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 4 1 q11EdgeS000G006082P05LogH5 q11EdgeS000G006082P05LogH4 q11EdgeS000G006082P05LogH5_exact hBridge32
theorem q11EdgeS000G006082P05LogH3_exact : hsum (q11EdgeS000G006082P05LogY ^ 2) 3 3 = q11EdgeS000G006082P05LogH3 := by
  have hBridge1 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt2 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge6 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge8 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogH3 = N3.frac (51418388381434384735569046803677442307667326773553) (358162226032439618186075539662818632514724388912811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P05LogH4 = N3.frac (63091688882012427133867220) (564909323161605910314987699) := rfl
  have hInt19 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564909323161605910314987699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (358162226032439618186075539662818632514724388912811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35998478722295480121201 : Int) * (63091688882012427133867220 : Int) * (358162226032439618186075539662818632514724388912811 : Int) = (252356091085867851843969708989066234135271214580 : Int) * 5706154779410160710252401 * 564909323161605910314987699 := rfl
  have hBridge23 : ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH4) = N3.frac (252356091085867851843969708989066234135271214580) (358162226032439618186075539662818632514724388912811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358162226032439618186075539662818632514724388912811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (358162226032439618186075539662818632514724388912811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 358162226032439618186075539662818632514724388912811 + (252356091085867851843969708989066234135271214580 : Int) * 7) * (358162226032439618186075539662818632514724388912811 : Int) = (51418388381434384735569046803677442307667326773553 : Int) * 7 * 358162226032439618186075539662818632514724388912811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH4)) = N3.frac (51418388381434384735569046803677442307667326773553) (358162226032439618186075539662818632514724388912811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358162226032439618186075539662818632514724388912811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358162226032439618186075539662818632514724388912811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51418388381434384735569046803677442307667326773553 : Int) * 358162226032439618186075539662818632514724388912811 = (51418388381434384735569046803677442307667326773553 : Int) * 358162226032439618186075539662818632514724388912811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH4)) = q11EdgeS000G006082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 3 2 q11EdgeS000G006082P05LogH4 q11EdgeS000G006082P05LogH3 q11EdgeS000G006082P05LogH4_exact hBridge32
theorem q11EdgeS000G006082P05LogH2_exact : hsum (q11EdgeS000G006082P05LogY ^ 2) 2 4 = q11EdgeS000G006082P05LogH2 := by
  have hBridge1 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt2 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge6 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge8 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogH2 = N3.frac (2052984016679606563508323923992859532688403860325684367498342153905399394976) (10218645489395938046782283363710700180328289314312973142249563191708962046055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P05LogH3 = N3.frac (51418388381434384735569046803677442307667326773553) (358162226032439618186075539662818632514724388912811) := rfl
  have hInt19 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358162226032439618186075539662818632514724388912811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2043729097879187609356456672742140036065657862862594628449912638341792409211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35998478722295480121201 : Int) * (51418388381434384735569046803677442307667326773553 : Int) * (2043729097879187609356456672742140036065657862862594628449912638341792409211 : Int) = (1850983760083790830373450250143899324549199492617947809685903112721397153 : Int) * 5706154779410160710252401 * 358162226032439618186075539662818632514724388912811 := rfl
  have hBridge23 : ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH3) = N3.frac (1850983760083790830373450250143899324549199492617947809685903112721397153) (2043729097879187609356456672742140036065657862862594628449912638341792409211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2043729097879187609356456672742140036065657862862594628449912638341792409211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10218645489395938046782283363710700180328289314312973142249563191708962046055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2043729097879187609356456672742140036065657862862594628449912638341792409211 + (1850983760083790830373450250143899324549199492617947809685903112721397153 : Int) * 5) * (10218645489395938046782283363710700180328289314312973142249563191708962046055 : Int) = (2052984016679606563508323923992859532688403860325684367498342153905399394976 : Int) * 5 * 2043729097879187609356456672742140036065657862862594628449912638341792409211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH3)) = N3.frac (2052984016679606563508323923992859532688403860325684367498342153905399394976) (10218645489395938046782283363710700180328289314312973142249563191708962046055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10218645489395938046782283363710700180328289314312973142249563191708962046055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10218645489395938046782283363710700180328289314312973142249563191708962046055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2052984016679606563508323923992859532688403860325684367498342153905399394976 : Int) * 10218645489395938046782283363710700180328289314312973142249563191708962046055 = (2052984016679606563508323923992859532688403860325684367498342153905399394976 : Int) * 10218645489395938046782283363710700180328289314312973142249563191708962046055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH3)) = q11EdgeS000G006082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 2 3 q11EdgeS000G006082P05LogH3 q11EdgeS000G006082P05LogH2 q11EdgeS000G006082P05LogH3_exact hBridge32
theorem q11EdgeS000G006082P05LogH1_exact : hsum (q11EdgeS000G006082P05LogY ^ 2) 1 5 = q11EdgeS000G006082P05LogH1 := by
  have hBridge1 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt2 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge6 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge8 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogH1 = N3.frac (58530885702739673178384357988125398527715850427212090851267534698160150077661775565696668690087786583) (174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P05LogH2 = N3.frac (2052984016679606563508323923992859532688403860325684367498342153905399394976) (10218645489395938046782283363710700180328289314312973142249563191708962046055) := rfl
  have hInt19 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10218645489395938046782283363710700180328289314312973142249563191708962046055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58309172798414712600582783548923265726243093983606128411805054594490507526204502332168505228436328055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35998478722295480121201 : Int) * (2052984016679606563508323923992859532688403860325684367498342153905399394976 : Int) * (58309172798414712600582783548923265726243093983606128411805054594490507526204502332168505228436328055 : Int) = (73904301441653525933858146400710933824252147868654146487493367889880850485757744509387820550486176 : Int) * 5706154779410160710252401 * 10218645489395938046782283363710700180328289314312973142249563191708962046055 := rfl
  have hBridge23 : ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH2) = N3.frac (73904301441653525933858146400710933824252147868654146487493367889880850485757744509387820550486176) (58309172798414712600582783548923265726243093983606128411805054594490507526204502332168505228436328055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58309172798414712600582783548923265726243093983606128411805054594490507526204502332168505228436328055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58309172798414712600582783548923265726243093983606128411805054594490507526204502332168505228436328055 + (73904301441653525933858146400710933824252147868654146487493367889880850485757744509387820550486176 : Int) * 3) * (174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165 : Int) = (58530885702739673178384357988125398527715850427212090851267534698160150077661775565696668690087786583 : Int) * 3 * 58309172798414712600582783548923265726243093983606128411805054594490507526204502332168505228436328055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH2)) = N3.frac (58530885702739673178384357988125398527715850427212090851267534698160150077661775565696668690087786583) (174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58530885702739673178384357988125398527715850427212090851267534698160150077661775565696668690087786583 : Int) * 174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165 = (58530885702739673178384357988125398527715850427212090851267534698160150077661775565696668690087786583 : Int) * 174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH2)) = q11EdgeS000G006082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 1 4 q11EdgeS000G006082P05LogH2 q11EdgeS000G006082P05LogH1 q11EdgeS000G006082P05LogH2_exact hBridge32
theorem q11EdgeS000G006082P05LogH0_exact : hsum (q11EdgeS000G006082P05LogY ^ 2) 0 6 = q11EdgeS000G006082P05LogH0 := by
  have hBridge1 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt2 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge6 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge8 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P05LogH0 = N3.frac (333423505994982775277360977723691946826244465684673866533768662321932680585298992590369384711726621135400094793998568241292116) (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P05LogH1 = N3.frac (58530885702739673178384357988125398527715850427212090851267534698160150077661775565696668690087786583) (174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165) := rfl
  have hInt19 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35998478722295480121201 : Int) * (58530885702739673178384357988125398527715850427212090851267534698160150077661775565696668690087786583 : Int) * (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 : Int) = (702340947855727618406250272687221008853147678047294989577468876931460003178707636437042297317748569874250556004291553882061 : Int) * 5706154779410160710252401 * 174927518395244137801748350646769797178729281950818385235415163783471522578613506996505515685308984165 := rfl
  have hBridge23 : ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH1) = N3.frac (702340947855727618406250272687221008853147678047294989577468876931460003178707636437042297317748569874250556004291553882061) (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 + (702340947855727618406250272687221008853147678047294989577468876931460003178707636437042297317748569874250556004291553882061 : Int) * 1) * (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 : Int) = (333423505994982775277360977723691946826244465684673866533768662321932680585298992590369384711726621135400094793998568241292116 : Int) * 1 * 332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH1)) = N3.frac (333423505994982775277360977723691946826244465684673866533768662321932680585298992590369384711726621135400094793998568241292116) (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333423505994982775277360977723691946826244465684673866533768662321932680585298992590369384711726621135400094793998568241292116 : Int) * 332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 = (333423505994982775277360977723691946826244465684673866533768662321932680585298992590369384711726621135400094793998568241292116 : Int) * 332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P05LogY ^ 2) * q11EdgeS000G006082P05LogH1)) = q11EdgeS000G006082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 0 5 q11EdgeS000G006082P05LogH1 q11EdgeS000G006082P05LogH0 q11EdgeS000G006082P05LogH1_exact hBridge32
theorem q11EdgeS000G006082P05LogP0_exact : (q11EdgeS000G006082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P05LogP0 := by
  have hBridge1 : q11EdgeS000G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P05LogP1_exact : (q11EdgeS000G006082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P05LogP1 := by
  have hBridge1 : q11EdgeS000G006082P05LogP1 = N3.frac (35998478722295480121201) (5706154779410160710252401) := rfl
  have hBridge2 : q11EdgeS000G006082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt4 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge8 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge10 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35998478722295480121201 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 1 * 5706154779410160710252401 := rfl
  have hBridge15 : (q11EdgeS000G006082P05LogP0 * (q11EdgeS000G006082P05LogY ^ 2)) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35998478722295480121201 : Int) * 5706154779410160710252401 = (35998478722295480121201 : Int) * 5706154779410160710252401 := rfl
  have hBridge19 : (q11EdgeS000G006082P05LogP0 * (q11EdgeS000G006082P05LogY ^ 2)) = q11EdgeS000G006082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 0 q11EdgeS000G006082P05LogP0 q11EdgeS000G006082P05LogP1 q11EdgeS000G006082P05LogP0_exact hBridge19
theorem q11EdgeS000G006082P05LogP2_exact : (q11EdgeS000G006082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P05LogP2 := by
  have hBridge1 : q11EdgeS000G006082P05LogP2 = N3.frac (1295890470319560422995743667672268957649682401) (32560202366585419835097776332983512046793126264801) := rfl
  have hBridge2 : q11EdgeS000G006082P05LogP1 = N3.frac (35998478722295480121201) (5706154779410160710252401) := rfl
  have hBridge3 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt4 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge8 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge10 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge9.trans hBridge8
  have hInt11 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32560202366585419835097776332983512046793126264801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35998478722295480121201 : Int) * (35998478722295480121201 : Int) * (32560202366585419835097776332983512046793126264801 : Int) = (1295890470319560422995743667672268957649682401 : Int) * 5706154779410160710252401 * 5706154779410160710252401 := rfl
  have hBridge15 : (q11EdgeS000G006082P05LogP1 * (q11EdgeS000G006082P05LogY ^ 2)) = N3.frac (1295890470319560422995743667672268957649682401) (32560202366585419835097776332983512046793126264801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32560202366585419835097776332983512046793126264801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32560202366585419835097776332983512046793126264801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1295890470319560422995743667672268957649682401 : Int) * 32560202366585419835097776332983512046793126264801 = (1295890470319560422995743667672268957649682401 : Int) * 32560202366585419835097776332983512046793126264801 := rfl
  have hBridge19 : (q11EdgeS000G006082P05LogP1 * (q11EdgeS000G006082P05LogY ^ 2)) = q11EdgeS000G006082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 1 q11EdgeS000G006082P05LogP1 q11EdgeS000G006082P05LogP2 q11EdgeS000G006082P05LogP1_exact hBridge19
theorem q11EdgeS000G006082P05LogP3_exact : (q11EdgeS000G006082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P05LogP3 := by
  have hBridge1 : q11EdgeS000G006082P05LogP3 = N3.frac (46650085522224178300838842524254238507844141339609369613946636683601) (185793554352653419032405152067467276005968896623872238949992058031072037201) := rfl
  have hBridge2 : q11EdgeS000G006082P05LogP2 = N3.frac (1295890470319560422995743667672268957649682401) (32560202366585419835097776332983512046793126264801) := rfl
  have hBridge3 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt4 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge8 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge10 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge9.trans hBridge8
  have hInt11 : (32560202366585419835097776332983512046793126264801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185793554352653419032405152067467276005968896623872238949992058031072037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1295890470319560422995743667672268957649682401 : Int) * (35998478722295480121201 : Int) * (185793554352653419032405152067467276005968896623872238949992058031072037201 : Int) = (46650085522224178300838842524254238507844141339609369613946636683601 : Int) * 32560202366585419835097776332983512046793126264801 * 5706154779410160710252401 := rfl
  have hBridge15 : (q11EdgeS000G006082P05LogP2 * (q11EdgeS000G006082P05LogY ^ 2)) = N3.frac (46650085522224178300838842524254238507844141339609369613946636683601) (185793554352653419032405152067467276005968896623872238949992058031072037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185793554352653419032405152067467276005968896623872238949992058031072037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185793554352653419032405152067467276005968896623872238949992058031072037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46650085522224178300838842524254238507844141339609369613946636683601 : Int) * 185793554352653419032405152067467276005968896623872238949992058031072037201 = (46650085522224178300838842524254238507844141339609369613946636683601 : Int) * 185793554352653419032405152067467276005968896623872238949992058031072037201 := rfl
  have hBridge19 : (q11EdgeS000G006082P05LogP2 * (q11EdgeS000G006082P05LogY ^ 2)) = q11EdgeS000G006082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 2 q11EdgeS000G006082P05LogP2 q11EdgeS000G006082P05LogP3 q11EdgeS000G006082P05LogP2_exact hBridge19
theorem q11EdgeS000G006082P05LogP4_exact : (q11EdgeS000G006082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P05LogP4 := by
  have hBridge1 : q11EdgeS000G006082P05LogP4 = N3.frac (1679332111065051513600825002943899469271975547282724216111736906133599403625138736169124801) (1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601) := rfl
  have hBridge2 : q11EdgeS000G006082P05LogP3 = N3.frac (46650085522224178300838842524254238507844141339609369613946636683601) (185793554352653419032405152067467276005968896623872238949992058031072037201) := rfl
  have hBridge3 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt4 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge8 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge10 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge9.trans hBridge8
  have hInt11 : (185793554352653419032405152067467276005968896623872238949992058031072037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46650085522224178300838842524254238507844141339609369613946636683601 : Int) * (35998478722295480121201 : Int) * (1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601 : Int) = (1679332111065051513600825002943899469271975547282724216111736906133599403625138736169124801 : Int) * 185793554352653419032405152067467276005968896623872238949992058031072037201 * 5706154779410160710252401 := rfl
  have hBridge15 : (q11EdgeS000G006082P05LogP3 * (q11EdgeS000G006082P05LogY ^ 2)) = N3.frac (1679332111065051513600825002943899469271975547282724216111736906133599403625138736169124801) (1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1679332111065051513600825002943899469271975547282724216111736906133599403625138736169124801 : Int) * 1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601 = (1679332111065051513600825002943899469271975547282724216111736906133599403625138736169124801 : Int) * 1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601 := rfl
  have hBridge19 : (q11EdgeS000G006082P05LogP3 * (q11EdgeS000G006082P05LogY ^ 2)) = q11EdgeS000G006082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 3 q11EdgeS000G006082P05LogP3 q11EdgeS000G006082P05LogP4 q11EdgeS000G006082P05LogP3_exact hBridge19
theorem q11EdgeS000G006082P05LogP5_exact : (q11EdgeS000G006082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P05LogP5 := by
  have hBridge1 : q11EdgeS000G006082P05LogP5 = N3.frac (60453401267842806925907425084555632676097759166745495521836298247502643158654427170363748254694677280633575006001) (6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001) := rfl
  have hBridge2 : q11EdgeS000G006082P05LogP4 = N3.frac (1679332111065051513600825002943899469271975547282724216111736906133599403625138736169124801) (1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601) := rfl
  have hBridge3 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt4 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge8 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge10 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge9.trans hBridge8
  have hInt11 : (1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1679332111065051513600825002943899469271975547282724216111736906133599403625138736169124801 : Int) * (35998478722295480121201 : Int) * (6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001 : Int) = (60453401267842806925907425084555632676097759166745495521836298247502643158654427170363748254694677280633575006001 : Int) * 1060166778152994774556050609980423013204419890611020516578273719899827409567354587857609185971569601 * 5706154779410160710252401 := rfl
  have hBridge15 : (q11EdgeS000G006082P05LogP4 * (q11EdgeS000G006082P05LogY ^ 2)) = N3.frac (60453401267842806925907425084555632676097759166745495521836298247502643158654427170363748254694677280633575006001) (6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60453401267842806925907425084555632676097759166745495521836298247502643158654427170363748254694677280633575006001 : Int) * 6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001 = (60453401267842806925907425084555632676097759166745495521836298247502643158654427170363748254694677280633575006001 : Int) * 6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001 := rfl
  have hBridge19 : (q11EdgeS000G006082P05LogP4 * (q11EdgeS000G006082P05LogY ^ 2)) = q11EdgeS000G006082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 4 q11EdgeS000G006082P05LogP4 q11EdgeS000G006082P05LogP5 q11EdgeS000G006082P05LogP4_exact hBridge19
theorem q11EdgeS000G006082P05LogP6_exact : (q11EdgeS000G006082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P05LogP6 := by
  have hBridge1 : q11EdgeS000G006082P05LogP6 = N3.frac (2176230479230829886296667552102468161906643427372328772386484736615482781533833531539525124159165284503098407992449210643565099782327201) (34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401) := rfl
  have hBridge2 : q11EdgeS000G006082P05LogP5 = N3.frac (60453401267842806925907425084555632676097759166745495521836298247502643158654427170363748254694677280633575006001) (6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001) := rfl
  have hBridge3 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hInt4 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge8 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge10 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge9.trans hBridge8
  have hInt11 : (6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60453401267842806925907425084555632676097759166745495521836298247502643158654427170363748254694677280633575006001 : Int) * (35998478722295480121201 : Int) * (34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401 : Int) = (2176230479230829886296667552102468161906643427372328772386484736615482781533833531539525124159165284503098407992449210643565099782327201 : Int) * 6049475728129582684708267771836449560316205781938664937167112608090931283311277908253315316625615864827742622508986848862001 * 5706154779410160710252401 := rfl
  have hBridge15 : (q11EdgeS000G006082P05LogP5 * (q11EdgeS000G006082P05LogY ^ 2)) = N3.frac (2176230479230829886296667552102468161906643427372328772386484736615482781533833531539525124159165284503098407992449210643565099782327201) (34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2176230479230829886296667552102468161906643427372328772386484736615482781533833531539525124159165284503098407992449210643565099782327201 : Int) * 34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401 = (2176230479230829886296667552102468161906643427372328772386484736615482781533833531539525124159165284503098407992449210643565099782327201 : Int) * 34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401 := rfl
  have hBridge19 : (q11EdgeS000G006082P05LogP5 * (q11EdgeS000G006082P05LogY ^ 2)) = q11EdgeS000G006082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05LogY ^ 2) 5 q11EdgeS000G006082P05LogP5 q11EdgeS000G006082P05LogP6 q11EdgeS000G006082P05LogP5_exact hBridge19
def q11EdgeS000G006082P05LogPositive : QI := ⟨((468577380637 : Rat) / 549755813888), ((234288690319 : Rat) / 274877906944)⟩
theorem q11EdgeS000G006082P05LogPositive_exact : logPos q11EdgeS000G006082P05LogArgument q11EdgeS000G006082P05LogK = q11EdgeS000G006082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P05LogArgument q11EdgeS000G006082P05LogK q11EdgeS000G006082P05LogDown q11EdgeS000G006082P05LogUp q11EdgeS000G006082P05LogY q11EdgeS000G006082P05LogH0 q11EdgeS000G006082P05LogP6 q11EdgeS000G006082P05LogPositive
    q11EdgeS000G006082P05LogDown_exact q11EdgeS000G006082P05LogUp_exact q11EdgeS000G006082P05LogY_exact q11EdgeS000G006082P05LogH0_exact q11EdgeS000G006082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P05LogDown = N3.frac (1289244278425) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P05LogUp = N3.frac (644622139213) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G006082P05LogY = N3.frac (189732650649) (2388755906201) := rfl
  have hBridge7 : q11EdgeS000G006082P05LogH0 = N3.frac (333423505994982775277360977723691946826244465684673866533768662321932680585298992590369384711726621135400094793998568241292116) (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055) := rfl
  have hBridge8 : q11EdgeS000G006082P05LogP6 = N3.frac (2176230479230829886296667552102468161906643427372328772386484736615482781533833531539525124159165284503098407992449210643565099782327201) (34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1289244278425 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289244278424 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2388755906201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2388755906200 rfl
  have hInt15 : (0 : Int) * 2388755906201 ≤ (189732650649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189732650649 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G006082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189732650649 : Int) * (333423505994982775277360977723691946826244465684673866533768662321932680585298992590369384711726621135400094793998568241292116 : Int) * (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 : Int) = (63261325581110824048472004465114315397678525512419895312551582169711302455986638606360194031375108581476045912391213969931263381385983284 : Int) * 2388755906201 * 332721165047127047658954727451004725817391318006626571544191193445001220582120284953932342414408872565525844237994276687410055 := rfl
  have hBridge21 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0) = N3.frac (63261325581110824048472004465114315397678525512419895312551582169711302455986638606360194031375108581476045912391213969931263381385983284) (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (63261325581110824048472004465114315397678525512419895312551582169711302455986638606360194031375108581476045912391213969931263381385983284 : Int) * (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 : Int) = (126522651162221648096944008930228630795357051024839790625103164339422604911973277212720388062750217162952091824782427939862526762771966568 : Int) * 1 * 794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) = N3.frac (126522651162221648096944008930228630795357051024839790625103164339422604911973277212720388062750217162952091824782427939862526762771966568) (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82458049986741435573486914690692505816516043857815549048164876940131950127192085708697442616607051006443502667758963116955666987332685142198963649557937113100601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189732650649 : Int) * (2176230479230829886296667552102468161906643427372328772386484736615482781533833531539525124159165284503098407992449210643565099782327201 : Int) * (82458049986741435573486914690692505816516043857815549048164876940131950127192085708697442616607051006443502667758963116955666987332685142198963649557937113100601 : Int) = (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449 : Int) * 2388755906201 * 34519244838992380228928022696295522316360374023174519309595292972936890873617695889895702781252700646347124023748281289725992810626570811820327914401 := rfl
  have hBridge31 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) = N3.frac (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449) (82458049986741435573486914690692505816516043857815549048164876940131950127192085708697442616607051006443502667758963116955666987332685142198963649557937113100601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2388755906201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (189732650649 : Int) * (189732650649 : Int) * (5706154779410160710252401 : Int) = (35998478722295480121201 : Int) * 2388755906201 * 2388755906201 := rfl
  have hBridge36 : (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) = N3.frac (35998478722295480121201) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G006082P05LogY ^ 2) = (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogY) := pow_two q11EdgeS000G006082P05LogY
  have hBridge38 : (q11EdgeS000G006082P05LogY ^ 2) = N3.frac (35998478722295480121201) (5706154779410160710252401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5706154779410160710252401 - (35998478722295480121201 : Int) * 1) * (5706154779410160710252401 : Int) = (5670156300687865230131200 : Int) * 1 * 5706154779410160710252401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2)) = N3.frac (5670156300687865230131200) (5706154779410160710252401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82458049986741435573486914690692505816516043857815549048164876940131950127192085708697442616607051006443502667758963116955666987332685142198963649557937113100601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5706154779410160710252401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81937846018801308053113962133124690809916181184287788093897862924151395141696395819360250409088016756143551623844265795801300104603796760591170454804162097971200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5670156300687865230131200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449 : Int) * 5706154779410160710252401 * (81937846018801308053113962133124690809916181184287788093897862924151395141696395819360250409088016756143551623844265795801300104603796760591170454804162097971200 : Int) = (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449 : Int) * 82458049986741435573486914690692505816516043857815549048164876940131950127192085708697442616607051006443502667758963116955666987332685142198963649557937113100601 * (5670156300687865230131200 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))) = N3.frac (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449) (81937846018801308053113962133124690809916181184287788093897862924151395141696395819360250409088016756143551623844265795801300104603796760591170454804162097971200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81937846018801308053113962133124690809916181184287788093897862924151395141696395819360250409088016756143551623844265795801300104603796760591170454804162097971200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449 : Int) * (40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600 : Int) = (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449 : Int) * 1 * 81937846018801308053113962133124690809916181184287788093897862924151395141696395819360250409088016756143551623844265795801300104603796760591170454804162097971200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2)))) = N3.frac (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449) (40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G006082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G006082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G006082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G006082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644622139213 : Int) * 1099511627776 - (1289244278425 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G006082P05LogUp - q11EdgeS000G006082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1289244278425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1289244278425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1289244278425 : Int) = (1 : Int) * 1099511627776 * (1289244278425 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G006082P05LogUp - q11EdgeS000G006082P05LogDown) / q11EdgeS000G006082P05LogDown) = N3.frac (1) (1289244278425) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((126522651162221648096944008930228630795357051024839790625103164339422604911973277212720388062750217162952091824782427939862526762771966568 : Int) * 40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600 - (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449 : Int) * 794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055) * (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) = (71740320766715851329428397911598388643302666398850264788109628574856754869199492859660316666184103763287585811539782826930373926216706913625077832972044292334221 : Int) * 794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 * 40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) = N3.frac (71740320766715851329428397911598388643302666398850264788109628574856754869199492859660316666184103763287585811539782826930373926216706913625077832972044292334221) (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G006082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((71740320766715851329428397911598388643302666398850264788109628574856754869199492859660316666184103763287585811539782826930373926216706913625077832972044292334221 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600) * (8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 : Int) = (7326369266256231602201638794099026936621402834044940690183187236936286736302434669338903981474424855932298860771321042549160358478871764944761579631647037826011941665105647769 : Int) * 450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) + ((q11EdgeS000G006082P05LogK : Rat) * L2.lo)) = N3.frac (7326369266256231602201638794099026936621402834044940690183187236936286736302434669338903981474424855932298860771321042549160358478871764944761579631647037826011941665105647769) (8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((126522651162221648096944008930228630795357051024839790625103164339422604911973277212720388062750217162952091824782427939862526762771966568 : Int) * 40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600 + (412901977247608897047074017035951597213678347157846059020775946541436173233233625813310643517449256796075063801699435512911349536889112771543003449 : Int) * 794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055) * (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) = (71740320766724935172927845307333424271677457333988965711747101188155211940023404455471447805951996597444969695189296478334011313797990963314889393453018238410099 : Int) * 794789648124402457602144115564657764647856138290749024832050194215317581725193834023114998142573894664997415804815592723085734339204251055 * 40968923009400654026556981066562345404958090592143894046948931462075697570848197909680125204544008378071775811922132897900650052301898380295585227402081048985600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) = N3.frac (71740320766724935172927845307333424271677457333988965711747101188155211940023404455471447805951996597444969695189296478334011313797990963314889393453018238410099) (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1289244278425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((71740320766724935172927845307333424271677457333988965711747101188155211940023404455471447805951996597444969695189296478334011313797990963314889393453018238410099 : Int) * 1289244278425 + (1 : Int) * 450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600) * (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) = (71740320767074487356827355711935611592594352020462694435763395117217360801646212764797631719054346014412081950969086586678965834379777465785650499777027044531571 : Int) * 450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 * 1289244278425 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) + ((q11EdgeS000G006082P05LogUp - q11EdgeS000G006082P05LogDown) / q11EdgeS000G006082P05LogDown)) = N3.frac (71740320767074487356827355711935611592594352020462694435763395117217360801646212764797631719054346014412081950969086586678965834379777465785650499777027044531571) (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G006082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((71740320767074487356827355711935611592594352020462694435763395117217360801646212764797631719054346014412081950969086586678965834379777465785650499777027044531571 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600) * (8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 : Int) = (7326369266263072041575601500730508682218933435800933874217693186698138786453556918011773620416181532189069519582495203542877198118425102309673227759780880950031591886003758951 : Int) * 450658153103407194292126791732185799454538996513582834516438246082832673279330177006481377249984092158789533931143461876907150575320882183251437501422891538841600 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) + ((q11EdgeS000G006082P05LogUp - q11EdgeS000G006082P05LogDown) / q11EdgeS000G006082P05LogDown)) + ((q11EdgeS000G006082P05LogK : Rat) * L2.hi)) = N3.frac (7326369266263072041575601500730508682218933435800933874217693186698138786453556918011773620416181532189069519582495203542877198118425102309673227759780880950031591886003758951) (8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (937154761274 : Int) * 8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 ≤ (7326369266256231602201638794099026936621402834044940690183187236936286736302434669338903981474424855932298860771321042549160358478871764944761579631647037826011941665105647769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1325411236316414107107075260844155483238791695844398430635190805508874327973731622928917504504824122142606208772986615368862512003584960536595706864255886614666637504092831744 rfl
  have hInt114 : (7326369266256231602201638794099026936621402834044940690183187236936286736302434669338903981474424855932298860771321042549160358478871764944761579631647037826011941665105647769 : Int) * 1099511627776 < ((937154761274 : Int)+1) * 8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7270210885559486052578570638588709649179630936632080804373778426722889002091617517361941283985167870021805983212018989888308176154848613820464487178386545385333362495907168255 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) + ((q11EdgeS000G006082P05LogK : Rat) * L2.lo))) = N3.frac (937154761274) 1099511627776 := root129_rdn_cert (937154761274 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((937154761276 : Int)-1) * 8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 < (7326369266263072041575601500730508682218933435800933874217693186698138786453556918011773620416181532189069519582495203542877198118425102309673227759780880950031591886003758951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250931745209291907320673230182084053525238804708690970237048783420321429384734924538339884012189740568212788820669070619342903512440125966920787307084113204506835868740222975 rfl
  have hInt118 : (7326369266263072041575601500730508682218933435800933874217693186698138786453556918011773620416181532189069519582495203542877198118425102309673227759780880950031591886003758951 : Int) * 1099511627776 ≤ (937154761276 : Int) * 8595622121875900159685645899432865132418422632476479235008969232231763330065349140290858788489991992164412191985005605257170688158433574357060194042642432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8344690376666608252364972669250781078893183827767788264771920448811441900680614215752518904477802251596199403164336534637827784645993448390139406735558318795493164131259777024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) + ((q11EdgeS000G006082P05LogUp - q11EdgeS000G006082P05LogDown) / q11EdgeS000G006082P05LogDown)) + ((q11EdgeS000G006082P05LogK : Rat) * L2.hi))) = N3.frac (937154761276) 1099511627776 := root129_rup_cert (937154761276 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G006082P05LogPositive.lo = N3.frac (468577380637) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G006082P05LogPositive.hi = N3.frac (234288690319) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (937154761274 : Int) * 549755813888 = (468577380637 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) + ((q11EdgeS000G006082P05LogK : Rat) * L2.lo))) = q11EdgeS000G006082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (937154761276 : Int) * 274877906944 = (234288690319 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G006082P05LogY * q11EdgeS000G006082P05LogP6) / ((1 : Rat) - (q11EdgeS000G006082P05LogY ^ 2))))) + ((q11EdgeS000G006082P05LogUp - q11EdgeS000G006082P05LogDown) / q11EdgeS000G006082P05LogDown)) + ((q11EdgeS000G006082P05LogK : Rat) * L2.hi))) = q11EdgeS000G006082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G006082P05LogValue : QI := ⟨((468577380637 : Rat) / 549755813888), ((234288690319 : Rat) / 274877906944)⟩
theorem q11EdgeS000G006082P05LogValue_exact : logI q11EdgeS000G006082P05LogArgument = q11EdgeS000G006082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P05LogArgument q11EdgeS000G006082P05LogK q11EdgeS000G006082P05LogPositive q11EdgeS000G006082P05LogValue q11EdgeS000G006082P05LogK_exact q11EdgeS000G006082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P05LogArgument = N3.frac (14657739115562991272947752195510182763882089) (6250310691371812185767580303992703006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6250310691371812185767580303992703006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250310691371812185767580303992703006249999 rfl
  have hInt7 : (0 : Int) * 6250310691371812185767580303992703006250000 < (14657739115562991272947752195510182763882089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14657739115562991272947752195510182763882088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P05LogPositive.lo = N3.frac (468577380637) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G006082P05LogPositive.hi = N3.frac (234288690319) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G006082P05LogValue.lo = N3.frac (468577380637) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G006082P05LogValue.hi = N3.frac (234288690319) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468577380637 : Int) * 549755813888 = (468577380637 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G006082P05LogPositive.lo = q11EdgeS000G006082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (234288690319 : Int) * 274877906944 = (234288690319 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G006082P05LogPositive.hi = q11EdgeS000G006082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P05AtanMagnitude : Rat := ((3828436296632797252717 : Rat) / 28541867275000000000)
def q11EdgeS000G006082P05AtanReduced : Rat := ((28541867275000000000 : Rat) / 3828436296632797252717)
def q11EdgeS000G006082P05AtanRatio : Rat := ((28541867275000000000 : Rat) / 3828436296632797252717)
def q11EdgeS000G006082P05AtanDown : Rat := ((4098555195 : Rat) / 549755813888)
def q11EdgeS000G006082P05AtanUp : Rat := ((8197110391 : Rat) / 1099511627776)
def q11EdgeS000G006082P05AtanIndex : Nat := 0
theorem q11EdgeS000G006082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P05AtanArgument = q11EdgeS000G006082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P05AtanArgument = N3.frac (3828436296632797252717) (28541867275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28541867275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28541867274999999999 rfl
  have hInt5 : (0 : Int) * 28541867275000000000 ≤ (3828436296632797252717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828436296632797252717 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P05AtanMagnitude = N3.frac (3828436296632797252717) (28541867275000000000) := rfl
  have hInt8 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828436296632797252717 : Int) * 28541867275000000000 = (3828436296632797252717 : Int) * 28541867275000000000 := rfl
  have hBridge11 : q11EdgeS000G006082P05AtanArgument = q11EdgeS000G006082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P05AtanMagnitude = q11EdgeS000G006082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P05AtanMagnitude = N3.frac (3828436296632797252717) (28541867275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (28541867275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28541867274999999999 rfl
  have hInt5 : (1 : Int) * 28541867275000000000 < (3828436296632797252717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3799894429357797252716 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (28541867275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 28541867275000000000 * (3828436296632797252717 : Int) = (28541867275000000000 : Int) * 1 * (3828436296632797252717 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P05AtanMagnitude) = N3.frac (28541867275000000000) (3828436296632797252717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P05AtanReduced = N3.frac (28541867275000000000) (3828436296632797252717) := rfl
  have hInt14 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (28541867275000000000 : Int) * 3828436296632797252717 = (28541867275000000000 : Int) * 3828436296632797252717 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P05AtanMagnitude) = q11EdgeS000G006082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P05AtanIndex_exact : atIdx q11EdgeS000G006082P05AtanReduced = q11EdgeS000G006082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P05AtanReduced = N3.frac (28541867275000000000) (3828436296632797252717) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3828436296632797252717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3828436296632797252716 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (28541867275000000000 : Int) * 8 < (1 : Int) * 3828436296632797252717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3600101358432797252716 rfl
  have hBridge13 : q11EdgeS000G006082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P05AtanIndex]
theorem q11EdgeS000G006082P05AtanRatio_exact : (q11EdgeS000G006082P05AtanReduced - (q11EdgeS000G006082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P05AtanReduced * ((q11EdgeS000G006082P05AtanIndex : Rat) / 4)) = q11EdgeS000G006082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P05AtanReduced = N3.frac (28541867275000000000) (3828436296632797252717) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((28541867275000000000 : Int) * 1 - (0 : Int) * 3828436296632797252717) * (3828436296632797252717 : Int) = (28541867275000000000 : Int) * 3828436296632797252717 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P05AtanReduced - ((q11EdgeS000G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (28541867275000000000) (3828436296632797252717) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28541867275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3828436296632797252717 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P05AtanReduced * ((q11EdgeS000G006082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P05AtanReduced * ((q11EdgeS000G006082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (28541867275000000000 : Int) * 1 * (3828436296632797252717 : Int) = (28541867275000000000 : Int) * 3828436296632797252717 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P05AtanReduced - ((q11EdgeS000G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P05AtanReduced * ((q11EdgeS000G006082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (28541867275000000000) (3828436296632797252717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P05AtanRatio = N3.frac (28541867275000000000) (3828436296632797252717) := rfl
  have hInt35 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3828436296632797252717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (28541867275000000000 : Int) * 3828436296632797252717 = (28541867275000000000 : Int) * 3828436296632797252717 := rfl
  have hBridge38 : ((q11EdgeS000G006082P05AtanReduced - ((q11EdgeS000G006082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P05AtanReduced * ((q11EdgeS000G006082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P05AtanDown_exact : rdn q11EdgeS000G006082P05AtanRatio = q11EdgeS000G006082P05AtanDown := by
  have hBridge1 : q11EdgeS000G006082P05AtanRatio = N3.frac (28541867275000000000) (3828436296632797252717) := rfl
  have hInt2 : 0 < (3828436296632797252717 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8197110390 : Int) * 3828436296632797252717 ≤ (28541867275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2719971055390023570370 rfl
  have hInt4 : (28541867275000000000 : Int) * 1099511627776 < ((8197110390 : Int)+1) * 3828436296632797252717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1108465241242773682346 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P05AtanRatio) = N3.frac (8197110390) 1099511627776 := root129_rdn_cert (8197110390 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8197110390 : Int) * 549755813888 = (4098555195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P05AtanRatio) = q11EdgeS000G006082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P05AtanUp_exact : rup q11EdgeS000G006082P05AtanRatio = q11EdgeS000G006082P05AtanUp := by
  have hBridge1 : q11EdgeS000G006082P05AtanRatio = N3.frac (28541867275000000000) (3828436296632797252717) := rfl
  have hInt2 : 0 < (3828436296632797252717 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8197110391 : Int)-1) * 3828436296632797252717 < (28541867275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2719971055390023570369 rfl
  have hInt4 : (28541867275000000000 : Int) * 1099511627776 ≤ (8197110391 : Int) * 3828436296632797252717 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1108465241242773682347 rfl
  have hBridge5 : (rup q11EdgeS000G006082P05AtanRatio) = N3.frac (8197110391) 1099511627776 := root129_rup_cert (8197110391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P05AtanUp = N3.frac (8197110391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8197110391 : Int) * 1099511627776 = (8197110391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P05AtanRatio) = q11EdgeS000G006082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P05AtanH0 : Rat := ((27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039 : Rat) / (11 * 2 ^ 390))
def q11EdgeS000G006082P05AtanH1 : Rat := ((91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371 : Rat) / (33 * 2 ^ 312))
def q11EdgeS000G006082P05AtanH2 : Rat := ((303664783715812087143776478452192827995416981786263556776389650765154899 : Rat) / (55 * 2 ^ 234))
def q11EdgeS000G006082P05AtanH3 : Rat := ((1004738941677324527052877295520755510612814350871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G006082P05AtanH4 : Rat := ((3324394820548052077049759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G006082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P05AtanP1 : Rat := ((16798154686461488025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G006082P05AtanP2 : Rat := ((282178000870288053055586241497218400625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G006082P05AtanP3 : Rat := ((4740069707735563104925590155869344642229993441448090015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G006082P05AtanP4 : Rat := ((79624424175152285227639724197687080478616343835197551190777739170083000390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G006082P05AtanP5 : Rat := ((1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G006082P05AtanP6 : Rat := ((22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G006082P05AtanH6_exact : hsum (-q11EdgeS000G006082P05AtanDown ^ 2) 6 0 = q11EdgeS000G006082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge8 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (-16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P05AtanH5_exact : hsum (-q11EdgeS000G006082P05AtanDown ^ 2) 5 1 = q11EdgeS000G006082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge8 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (-16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16798154686461488025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH6)) = q11EdgeS000G006082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P05AtanDown ^ 2) 5 0 q11EdgeS000G006082P05AtanH6 q11EdgeS000G006082P05AtanH5 q11EdgeS000G006082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3cddc88fe86c3366 : q11EdgeS000G006082P05AtanH4 = N3.frac (3324394820548052077049759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanH4_exact : hsum (-q11EdgeS000G006082P05AtanDown ^ 2) 4 2 = q11EdgeS000G006082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge8 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (-16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P05AtanH4 = N3.frac (3324394820548052077049759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3cddc88fe86c3366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16798154686461488025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-16798154686461488025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH5) = N3.frac (-16798154686461488025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-16798154686461488025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324394820548052077049759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH5)) = N3.frac (3324394820548052077049759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324394820548052077049759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324394820548052077049759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH5)) = q11EdgeS000G006082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P05AtanDown ^ 2) 4 1 q11EdgeS000G006082P05AtanH5 q11EdgeS000G006082P05AtanH4 q11EdgeS000G006082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c9aaca433445d568 : q11EdgeS000G006082P05AtanH3 = N3.frac (1004738941677324527052877295520755510612814350871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanH3_exact : hsum (-q11EdgeS000G006082P05AtanDown ^ 2) 3 3 = q11EdgeS000G006082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge8 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (-16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P05AtanH3 = N3.frac (1004738941677324527052877295520755510612814350871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c9aaca433445d568
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P05AtanH4 = N3.frac (3324394820548052077049759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3cddc88fe86c3366
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16798154686461488025 : Int) * (3324394820548052077049759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-6204855381604173165146710241295057234181775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH4) = N3.frac (-6204855381604173165146710241295057234181775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-6204855381604173165146710241295057234181775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004738941677324527052877295520755510612814350871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH4)) = N3.frac (1004738941677324527052877295520755510612814350871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004738941677324527052877295520755510612814350871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004738941677324527052877295520755510612814350871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH4)) = q11EdgeS000G006082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P05AtanDown ^ 2) 3 2 q11EdgeS000G006082P05AtanH4 q11EdgeS000G006082P05AtanH3 q11EdgeS000G006082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_215e5c2a98a7f671 : q11EdgeS000G006082P05AtanH2 = N3.frac (303664783715812087143776478452192827995416981786263556776389650765154899) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanH2_exact : hsum (-q11EdgeS000G006082P05AtanDown ^ 2) 2 4 = q11EdgeS000G006082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge8 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (-16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P05AtanH2 = N3.frac (303664783715812087143776478452192827995416981786263556776389650765154899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_215e5c2a98a7f671
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P05AtanH3 = N3.frac (1004738941677324527052877295520755510612814350871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c9aaca433445d568
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16798154686461488025 : Int) * (1004738941677324527052877295520755510612814350871 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-2411108594543900670555897599258382486362597846690330152283016402825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH3) = N3.frac (-2411108594543900670555897599258382486362597846690330152283016402825) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-2411108594543900670555897599258382486362597846690330152283016402825 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (303664783715812087143776478452192827995416981786263556776389650765154899 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH3)) = N3.frac (303664783715812087143776478452192827995416981786263556776389650765154899) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (303664783715812087143776478452192827995416981786263556776389650765154899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (303664783715812087143776478452192827995416981786263556776389650765154899 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH3)) = q11EdgeS000G006082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P05AtanDown ^ 2) 2 3 q11EdgeS000G006082P05AtanH3 q11EdgeS000G006082P05AtanH2 q11EdgeS000G006082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_56108d6c105b029f : q11EdgeS000G006082P05AtanH1 = N3.frac (91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371) (((33 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanH1_exact : hsum (-q11EdgeS000G006082P05AtanDown ^ 2) 1 5 = q11EdgeS000G006082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge8 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (-16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P05AtanH1 = N3.frac (91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56108d6c105b029f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P05AtanH2 = N3.frac (303664783715812087143776478452192827995416981786263556776389650765154899) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_215e5c2a98a7f671
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16798154686461488025 : Int) * (303664783715812087143776478452192827995416981786263556776389650765154899 : Int) * (((11 * 2 ^ 312 : Nat) : Int) : Int) = (-1020201601937816593049746297723078055729832656845533901734068121421760335742951557431716895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH2) = N3.frac (-1020201601937816593049746297723078055729832656845533901734068121421760335742951557431716895) (((11 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 312 : Nat) : Int) + (-1020201601937816593049746297723078055729832656845533901734068121421760335742951557431716895 : Int) * 3) * (((33 * 2 ^ 312 : Nat) : Int) : Int) = (91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371 : Int) * 3 * ((11 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH2)) = N3.frac (91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371) (((33 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371 : Int) * ((33 * 2 ^ 312 : Nat) : Int) = (91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371 : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH2)) = q11EdgeS000G006082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P05AtanDown ^ 2) 1 4 q11EdgeS000G006082P05AtanH2 q11EdgeS000G006082P05AtanH1 q11EdgeS000G006082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_657dfc7c8360955f : q11EdgeS000G006082P05AtanH0 = N3.frac (27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039) (((11 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanH0_exact : hsum (-q11EdgeS000G006082P05AtanDown ^ 2) 0 6 = q11EdgeS000G006082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge8 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (-16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P05AtanH0 = N3.frac (27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_657dfc7c8360955f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P05AtanH1 = N3.frac (91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371) (((33 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_56108d6c105b029f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16798154686461488025 : Int) * (91777632344920791653131939698079773190167770447041887106956741881746738561129669779126857022371 : Int) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (-513898288295723547632307198112336170377306611027709154848755701471139621599099781927546490451354953317405791202425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((33 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH1) = N3.frac (-513898288295723547632307198112336170377306611027709154848755701471139621599099781927546490451354953317405791202425) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 390 : Nat) : Int) + (-513898288295723547632307198112336170377306611027709154848755701471139621599099781927546490451354953317405791202425 : Int) * 1) * (((11 * 2 ^ 390 : Nat) : Int) : Int) = (27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039 : Int) * 1 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH1)) = N3.frac (27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039) (((11 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039 : Int) * ((11 * 2 ^ 390 : Nat) : Int) = (27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039 : Int) * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P05AtanDown ^ 2)) * q11EdgeS000G006082P05AtanH1)) = q11EdgeS000G006082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P05AtanDown ^ 2) 0 5 q11EdgeS000G006082P05AtanH1 q11EdgeS000G006082P05AtanH0 q11EdgeS000G006082P05AtanH1_exact hBridge33
theorem q11EdgeS000G006082P05AtanP0_exact : (q11EdgeS000G006082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b625b4d90c7c3a24 : q11EdgeS000G006082P05AtanP1 = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanP1_exact : (q11EdgeS000G006082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P05AtanP1 = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b625b4d90c7c3a24
  have hBridge2 : q11EdgeS000G006082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge10 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16798154686461488025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P05AtanP0 * (q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16798154686461488025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (16798154686461488025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P05AtanP0 * (q11EdgeS000G006082P05AtanDown ^ 2)) = q11EdgeS000G006082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05AtanDown ^ 2) 0 q11EdgeS000G006082P05AtanP0 q11EdgeS000G006082P05AtanP1 q11EdgeS000G006082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69a6625913cc75e7 : q11EdgeS000G006082P05AtanP2 = N3.frac (282178000870288053055586241497218400625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanP2_exact : (q11EdgeS000G006082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P05AtanP2 = N3.frac (282178000870288053055586241497218400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69a6625913cc75e7
  have hBridge2 : q11EdgeS000G006082P05AtanP1 = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b625b4d90c7c3a24
  have hBridge3 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge10 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16798154686461488025 : Int) * (16798154686461488025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (282178000870288053055586241497218400625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P05AtanP1 * (q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (282178000870288053055586241497218400625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (282178000870288053055586241497218400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (282178000870288053055586241497218400625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P05AtanP1 * (q11EdgeS000G006082P05AtanDown ^ 2)) = q11EdgeS000G006082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05AtanDown ^ 2) 1 q11EdgeS000G006082P05AtanP1 q11EdgeS000G006082P05AtanP2 q11EdgeS000G006082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e044c08700daf1f0 : q11EdgeS000G006082P05AtanP3 = N3.frac (4740069707735563104925590155869344642229993441448090015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanP3_exact : (q11EdgeS000G006082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P05AtanP3 = N3.frac (4740069707735563104925590155869344642229993441448090015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e044c08700daf1f0
  have hBridge2 : q11EdgeS000G006082P05AtanP2 = N3.frac (282178000870288053055586241497218400625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69a6625913cc75e7
  have hBridge3 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge10 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (282178000870288053055586241497218400625 : Int) * (16798154686461488025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4740069707735563104925590155869344642229993441448090015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P05AtanP2 * (q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (4740069707735563104925590155869344642229993441448090015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4740069707735563104925590155869344642229993441448090015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4740069707735563104925590155869344642229993441448090015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P05AtanP2 * (q11EdgeS000G006082P05AtanDown ^ 2)) = q11EdgeS000G006082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05AtanDown ^ 2) 2 q11EdgeS000G006082P05AtanP2 q11EdgeS000G006082P05AtanP3 q11EdgeS000G006082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31624ea4b9d55ad3 : q11EdgeS000G006082P05AtanP4 = N3.frac (79624424175152285227639724197687080478616343835197551190777739170083000390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanP4_exact : (q11EdgeS000G006082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P05AtanP4 = N3.frac (79624424175152285227639724197687080478616343835197551190777739170083000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31624ea4b9d55ad3
  have hBridge2 : q11EdgeS000G006082P05AtanP3 = N3.frac (4740069707735563104925590155869344642229993441448090015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e044c08700daf1f0
  have hBridge3 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge10 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4740069707735563104925590155869344642229993441448090015625 : Int) * (16798154686461488025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (79624424175152285227639724197687080478616343835197551190777739170083000390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P05AtanP3 * (q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (79624424175152285227639724197687080478616343835197551190777739170083000390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79624424175152285227639724197687080478616343835197551190777739170083000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (79624424175152285227639724197687080478616343835197551190777739170083000390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P05AtanP3 * (q11EdgeS000G006082P05AtanDown ^ 2)) = q11EdgeS000G006082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05AtanDown ^ 2) 3 q11EdgeS000G006082P05AtanP3 q11EdgeS000G006082P05AtanP4 q11EdgeS000G006082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_118aea73d20c91ee : q11EdgeS000G006082P05AtanP5 = N3.frac (1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanP5_exact : (q11EdgeS000G006082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P05AtanP5 = N3.frac (1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_118aea73d20c91ee
  have hBridge2 : q11EdgeS000G006082P05AtanP4 = N3.frac (79624424175152285227639724197687080478616343835197551190777739170083000390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_31624ea4b9d55ad3
  have hBridge3 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge10 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79624424175152285227639724197687080478616343835197551190777739170083000390625 : Int) * (16798154686461488025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P05AtanP4 * (q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P05AtanP4 * (q11EdgeS000G006082P05AtanDown ^ 2)) = q11EdgeS000G006082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05AtanDown ^ 2) 4 q11EdgeS000G006082P05AtanP4 q11EdgeS000G006082P05AtanP5 q11EdgeS000G006082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2224c3a9f2f2bcee : q11EdgeS000G006082P05AtanP6 = N3.frac (22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanP6_exact : (q11EdgeS000G006082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P05AtanP6 = N3.frac (22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2224c3a9f2f2bcee
  have hBridge2 : q11EdgeS000G006082P05AtanP5 = N3.frac (1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_118aea73d20c91ee
  have hBridge3 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4098555195 : Int) * (4098555195 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (16798154686461488025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P05AtanDown ^ 2) = (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanDown) := pow_two q11EdgeS000G006082P05AtanDown
  have hBridge10 : (q11EdgeS000G006082P05AtanDown ^ 2) = N3.frac (16798154686461488025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1337543394114631763114638091935064953035063579329503667520314202608283921084283917155093759765625 : Int) * (16798154686461488025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P05AtanP5 * (q11EdgeS000G006082P05AtanDown ^ 2)) = N3.frac (22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P05AtanP5 * (q11EdgeS000G006082P05AtanDown ^ 2)) = q11EdgeS000G006082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P05AtanDown ^ 2) 5 q11EdgeS000G006082P05AtanP5 q11EdgeS000G006082P05AtanP6 q11EdgeS000G006082P05AtanP5_exact hBridge19
def q11EdgeS000G006082P05AtanSeries : QI := ⟨((446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Rat) / (143 * 2 ^ 507)), ((446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS000G006082P05AtanShifted : QI := ⟨((446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Rat) / (143 * 2 ^ 507)), ((446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Rat) / (143 * 2 ^ 507))⟩
def q11EdgeS000G006082P05AtanPositive : QI := ⟨((8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567 : Rat) / (13637542724609375 * 2 ^ 507)), ((8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS000G006082P05AtanValue : QI := ⟨((1718911867649 : Rat) / 1099511627776), ((1718911867651 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_62db291849e3874c : q11EdgeS000G006082P05AtanSeries.lo = N3.frac (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_38e5c6e4a5904da1 : q11EdgeS000G006082P05AtanSeries.hi = N3.frac (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanSeries_exact : atser q11EdgeS000G006082P05AtanRatio = q11EdgeS000G006082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P05AtanRatio q11EdgeS000G006082P05AtanDown q11EdgeS000G006082P05AtanUp q11EdgeS000G006082P05AtanH0 q11EdgeS000G006082P05AtanP6 q11EdgeS000G006082P05AtanSeries
    q11EdgeS000G006082P05AtanDown_exact q11EdgeS000G006082P05AtanUp_exact q11EdgeS000G006082P05AtanH0_exact q11EdgeS000G006082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P05AtanDown = N3.frac (4098555195) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082P05AtanUp = N3.frac (8197110391) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082P05AtanH0 = N3.frac (27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039) (((11 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_657dfc7c8360955f
  have hBridge7 : q11EdgeS000G006082P05AtanP6 = N3.frac (22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2224c3a9f2f2bcee
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4098555195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4098555195 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (4098555195 : Int) * (27738498463973417641896811923302991782605759139796646745080749800887516987512437170653715896948529256174548699384796039 : Int) * (((11 * 2 ^ 429 : Nat) : Int) : Int) = (113687766981017771218100828162191418529641144759332277760630547790922748359819849492893888835492479230503682398644049109658872605 : Int) * 549755813888 * ((11 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanH0) = N3.frac (113687766981017771218100828162191418529641144759332277760630547790922748359819849492893888835492479230503682398644049109658872605) (((11 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4098555195 : Int) * (22468260834192306632030357855195152330177204740844704017584755494490904420121564879293716072843459693352812744140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (92087407164593911975740976585119149321664137761167690339509370984750490191337702267558807941207560147964277640359764404296875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanP6) = N3.frac (92087407164593911975740976585119149321664137761167690339509370984750490191337702267558807941207560147964277640359764404296875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (92087407164593911975740976585119149321664137761167690339509370984750490191337702267558807941207560147964277640359764404296875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (92087407164593911975740976585119149321664137761167690339509370984750490191337702267558807941207560147964277640359764404296875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanP6) / (13 : Rat)) = N3.frac (92087407164593911975740976585119149321664137761167690339509370984750490191337702267558807941207560147964277640359764404296875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((113687766981017771218100828162191418529641144759332277760630547790922748359819849492893888835492479230503682398644049109658872605 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (92087407164593911975740976585119149321664137761167690339509370984750490191337702267558807941207560147964277640359764404296875 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanH0) - ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanP6) / (13 : Rat))) = N3.frac (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((113687766981017771218100828162191418529641144759332277760630547790922748359819849492893888835492479230503682398644049109658872605 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (92087407164593911975740976585119149321664137761167690339509370984750490191337702267558807941207560147964277640359764404296875 : Int) * ((11 * 2 ^ 429 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (446680249852472625980666554323007783899578136116371355834404146175769019569708064543504811156208126051791773042196427942818096994057258676603145892068185 : Int) * ((11 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanH0) + ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanP6) / (13 : Rat))) = N3.frac (446680249852472625980666554323007783899578136116371355834404146175769019569708064543504811156208126051791773042196427942818096994057258676603145892068185) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8197110391 : Int) * 549755813888 - (4098555195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G006082P05AtanUp - q11EdgeS000G006082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((446680249852472625980666554323007783899578136116371355834404146175769019569708064543504811156208126051791773042196427942818096994057258676603145892068185 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 507 : Nat) : Int)) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Int) * ((143 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanH0) + ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P05AtanUp - q11EdgeS000G006082P05AtanDown)) = N3.frac (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P05AtanSeries.lo = N3.frac (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62db291849e3874c
  have hBridge52 : q11EdgeS000G006082P05AtanSeries.hi = N3.frac (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38e5c6e4a5904da1
  have hInt53 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanH0) - ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanP6) / (13 : Rat))) = q11EdgeS000G006082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanH0) + ((q11EdgeS000G006082P05AtanDown * q11EdgeS000G006082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P05AtanUp - q11EdgeS000G006082P05AtanDown)) = q11EdgeS000G006082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fc7e491771e93f73 : q11EdgeS000G006082P05AtanShifted.lo = N3.frac (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99205d57d15f7ecb : q11EdgeS000G006082P05AtanShifted.hi = N3.frac (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889) (((143 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanShifted_exact : atanS q11EdgeS000G006082P05AtanReduced = q11EdgeS000G006082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P05AtanReduced q11EdgeS000G006082P05AtanRatio q11EdgeS000G006082P05AtanIndex q11EdgeS000G006082P05AtanSeries q11EdgeS000G006082P05AtanShifted
    q11EdgeS000G006082P05AtanIndex_exact q11EdgeS000G006082P05AtanRatio_exact q11EdgeS000G006082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P05AtanSeries.lo = N3.frac (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62db291849e3874c
  have hBridge5 : q11EdgeS000G006082P05AtanSeries.hi = N3.frac (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_38e5c6e4a5904da1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Int) * 1) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Int) * 1 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P05AtanSeries.lo) = N3.frac (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 507 : Nat) : Int) + (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Int) * 1) * (((143 * 2 ^ 507 : Nat) : Int) : Int) = (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Int) * 1 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P05AtanSeries.hi) = N3.frac (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889) (((143 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P05AtanShifted.lo = N3.frac (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc7e491771e93f73
  have hBridge17 : q11EdgeS000G006082P05AtanShifted.hi = N3.frac (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99205d57d15f7ecb
  have hInt18 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P05AtanSeries.lo) = q11EdgeS000G006082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Int) * ((143 * 2 ^ 507 : Nat) : Int) = (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Int) * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P05AtanSeries.hi) = q11EdgeS000G006082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_062e917f342af206 : q11EdgeS000G006082P05AtanPositive.lo = N3.frac (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36b5ed2609d12a04 : q11EdgeS000G006082P05AtanPositive.hi = N3.frac (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G006082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P05AtanPositive_exact : atanP q11EdgeS000G006082P05AtanMagnitude = q11EdgeS000G006082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P05AtanMagnitude q11EdgeS000G006082P05AtanReduced q11EdgeS000G006082P05AtanShifted q11EdgeS000G006082P05AtanPositive
    q11EdgeS000G006082P05AtanReduced_exact q11EdgeS000G006082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P05AtanMagnitude = N3.frac (3828436296632797252717) (28541867275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28541867275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28541867274999999999 rfl
  have hInt7 : (1 : Int) * 28541867275000000000 < (3828436296632797252717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3799894429357797252716 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P05AtanShifted.lo = N3.frac (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fc7e491771e93f73
  have hBridge24 : q11EdgeS000G006082P05AtanShifted.hi = N3.frac (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889) (((143 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_99205d57d15f7ecb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 507 : Nat) : Int) - (446680249906966039395606360119830098823946151463301230639224809575776276067074783128859606526960539716108100175479539655508666705244888134871972161452889 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567 : Int) * 100000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P05AtanShifted.hi) = N3.frac (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 507 : Nat) : Int) - (446680249852472625980666552297084826278512072650069870961782861099157988824018877074298649491697341842362323155902653236251773738843150588688328997536935 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569 : Int) * 200000000000000000000 * ((143 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P05AtanShifted.lo) = N3.frac (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P05AtanPositive.lo = N3.frac (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_062e917f342af206
  have hBridge46 : q11EdgeS000G006082P05AtanPositive.hi = N3.frac (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36b5ed2609d12a04
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P05AtanShifted.hi) = q11EdgeS000G006082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P05AtanShifted.lo) = q11EdgeS000G006082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P05AtanValue_exact : atanI q11EdgeS000G006082P05AtanArgument = q11EdgeS000G006082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P05AtanArgument q11EdgeS000G006082P05AtanMagnitude q11EdgeS000G006082P05AtanPositive q11EdgeS000G006082P05AtanValue
    q11EdgeS000G006082P05AtanMagnitude_exact q11EdgeS000G006082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P05AtanArgument = N3.frac (3828436296632797252717) (28541867275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28541867275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28541867274999999999 rfl
  have hInt7 : (0 : Int) * 28541867275000000000 ≤ (3828436296632797252717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828436296632797252717 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P05AtanPositive.lo = N3.frac (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_062e917f342af206
  have hBridge10 : q11EdgeS000G006082P05AtanPositive.hi = N3.frac (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_36b5ed2609d12a04
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1718911867649 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 371896585813256290298936818647560123886602295711525593385653371510557579611466691339660290439165613035178008964907169292921553383458997359653155969561678447639099604992 rfl
  have hInt13 : (8933007719769172598204774354065778079484040688445659245822544873895972245956690215656772443074987272199713172828424818812054881073574775319964743993174679610437271256567 : Int) * 1099511627776 < ((1718911867649 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5342151960685135890021938750765851482155631744622437601146947527387722851124232299728548000608250090975769205759715513254906421299910280064980382180838321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P05AtanPositive.lo) = N3.frac (1718911867649) 1099511627776 := root129_rdn_cert (1718911867649 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1718911867651 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 371896617226570595490025995451435037007112238115835188890667742418800912815544315919940391270668013099032163212263987586276820000665918446356518055900431907781601132543 rfl
  have hInt17 : (8933007719774369495112058186258904774782144135393414414173557011168852759794177124766147359350223307845833497522986170100059378820782038813020774884878798832338270978569 : Int) * 1099511627776 ≤ (1718911867651 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5342151929271821584830849573961976569035121802218128005641933156479479517920154675148267899776747690911915051512358694961551154682703358978277020094499568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS000G006082P05AtanPositive.hi) = N3.frac (1718911867651) 1099511627776 := root129_rup_cert (1718911867651 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P05AtanValue.lo = N3.frac (1718911867649) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082P05AtanValue.hi = N3.frac (1718911867651) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718911867649 : Int) * 1099511627776 = (1718911867649 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P05AtanPositive.lo) = q11EdgeS000G006082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718911867651 : Int) * 1099511627776 = (1718911867651 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P05AtanPositive.hi) = q11EdgeS000G006082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P05 : EV := ⟨⟨((-118318590099 : Rat) / 137438953472), ((-946548720789 : Rat) / 1099511627776)⟩, ⟨((468577380637 : Rat) / 1099511627776), ((234288690319 : Rat) / 549755813888)⟩, ⟨((1718911867649 : Rat) / 1099511627776), ((1718911867651 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082P05AtU_exact : edge q11EdgeS000G006082P05U q11EdgeS000G006082Y = q11EdgeS000G006082P05 := by
  refine q11Edge082_exact q11EdgeS000G006082P05U q11EdgeS000G006082Y q11EdgeS000G006082P05LogArgument q11EdgeS000G006082P05AtanArgument q11EdgeS000G006082P05LogValue q11EdgeS000G006082P05AtanValue q11EdgeS000G006082P05
    q11EdgeS000G006082P05LogArgument_exact q11EdgeS000G006082P05AtanArgument_exact q11EdgeS000G006082P05LogValue_exact q11EdgeS000G006082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P05U = N3.frac (3828436296632797252717) (2500062137502148602500) := rfl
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
  have hInt18 : (0 : Int) * 2500062137502148602500 ≤ (3828436296632797252717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3828436296632797252717 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P05LogValue.lo = N3.frac (468577380637) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G006082P05LogValue.hi = N3.frac (234288690319) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468577380637 : Int) * (1099511627776 : Int) = (468577380637 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.lo) = N3.frac (468577380637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (234288690319 : Int) * (549755813888 : Int) = (234288690319 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.hi) = N3.frac (234288690319) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P05AtanValue.lo = N3.frac (1718911867649) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082P05AtanValue.hi = N3.frac (1718911867651) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468577380637 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-630934247139 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.lo) - (1 : Rat)) = N3.frac (-630934247139) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748847390346133344632218583040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3828436296632797252717 : Int) * (-630934247139 : Int) * (2748847390346133344632218583040000 : Int) = (-2415491572535635215378627917226663 : Int) * 2500062137502148602500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.lo) - (1 : Rat))) = N3.frac (-2415491572535635215378627917226663) (2748847390346133344632218583040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1718911867649 : Int) * (8590148094831666701975683072 : Int) = (153315482449562888395234375 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P05AtanValue.lo) = N3.frac (153315482449562888395234375) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748847390346133344632218583040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (211449799257394872664016814080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2415491572535635215378627917226663 : Int) * 8590148094831666701975683072 + (153315482449562888395234375 : Int) * 2748847390346133344632218583040000) * (211449799257394872664016814080000 : Int) = (-182033124473213468545550224402051 : Int) * 2748847390346133344632218583040000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P05AtanValue.lo)) = N3.frac (-182033124473213468545550224402051) (211449799257394872664016814080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((234288690319 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315467123569 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.hi) - (1 : Rat)) = N3.frac (-315467123569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2500062137502148602500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (105724899628697436332008407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3828436296632797252717 : Int) * (-315467123569 : Int) * (105724899628697436332008407040000 : Int) = (-92903522020454106887769043075921 : Int) * 2500062137502148602500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.hi) - (1 : Rat))) = N3.frac (-92903522020454106887769043075921) (105724899628697436332008407040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1718911867651 : Int) * (8590148094831666701975683072 : Int) = (153315482449741275065703125 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P05AtanValue.hi) = N3.frac (153315482449741275065703125) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (105724899628697436332008407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374423695173066672316109291520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-92903522020454106887769043075921 : Int) * 8590148094831666701975683072 + (153315482449741275065703125 : Int) * 105724899628697436332008407040000) * (1374423695173066672316109291520000 : Int) = (-1183215309073944785530485059986973 : Int) * 105724899628697436332008407040000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P05AtanValue.hi)) = N3.frac (-1183215309073944785530485059986973) (1374423695173066672316109291520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (211449799257394872664016814080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-946548720792 : Int) * 211449799257394872664016814080000 ≤ (-182033124473213468545550224402051 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118144956499942141942123068391424 rfl
  have hInt80 : (-182033124473213468545550224402051 : Int) * 1099511627776 < ((-946548720792 : Int)+1) * 211449799257394872664016814080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93304842757452730721893745688575 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P05AtanValue.lo))) = N3.frac (-946548720792) 1099511627776 := root129_rdn_cert (-946548720792 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374423695173066672316109291520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-946548720789 : Int)-1) * 1374423695173066672316109291520000 < (-1183215309073944785530485059986973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155182054024516420963506115837951 rfl
  have hInt84 : (-1183215309073944785530485059986973 : Int) * 1099511627776 ≤ (-946548720789 : Int) * 1374423695173066672316109291520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1219241641148550251352603175682048 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P05AtanValue.hi))) = N3.frac (-946548720789) 1099511627776 := root129_rup_cert (-946548720789 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P05.g.lo = N3.frac (-118318590099) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-946548720792 : Int) * 137438953472 = (-118318590099 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P05AtanValue.lo))) = q11EdgeS000G006082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P05.g.hi = N3.frac (-946548720789) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-946548720789 : Int) * 1099511627776 = (-946548720789 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P05AtanValue.hi))) = q11EdgeS000G006082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P05.l.lo = N3.frac (468577380637) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468577380637 : Int) * 1099511627776 = (468577380637 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.lo) = q11EdgeS000G006082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P05.l.hi = N3.frac (234288690319) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (234288690319 : Int) * 549755813888 = (234288690319 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P05LogValue.hi) = q11EdgeS000G006082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P05.a.lo = N3.frac (1718911867649) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718911867649 : Int) * 1099511627776 = (1718911867649 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082P05AtanValue.lo = q11EdgeS000G006082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P05.a.hi = N3.frac (1718911867651) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718911867651 : Int) * 1099511627776 = (1718911867651 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082P05AtanValue.hi = q11EdgeS000G006082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P05_exact : edge (q11EdgeS000G006082X - pinnedEdge 5) q11EdgeS000G006082Y = q11EdgeS000G006082P05 := by
  rw [q11EdgeS000G006082P05U_exact]
  exact q11EdgeS000G006082P05AtU_exact

end Li2Lean.P0.Q11Data
end
